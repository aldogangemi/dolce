"""Emit a Lean file with a finite model (from a chase2.py JSON) of one of the generated theories,
every axiom discharged by the Lean kernel.

Usage: python3 tools/gen_model2.py MODEL.json OUT.lean NAMESPACE INSTANCE IDX1.json[,IDX2.json...]
  INSTANCE: the theory class to instantiate, e.g. DOLCE.Basic.TheoryDb or Bridge.TheoryWithKeysBr
  IDX: axiom indexes, either gen_lean.py's (axiom_index_<module>.json) or the DUL/d0 ones.

Representation: class `C` is a bit mask `m_C`; property `p` is the list of its rows `rl_p`, and
`p x y` reads `(rw rl_p x).testBit y` (see DOLCE/Kit.lean, "List-of-rows form"). Each axiom is
proved by a template lemma whose Boolean side condition the kernel evaluates; axioms that fit no
template fall back to `decide +kernel` on the statement itself.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_lean import tr, Fresh

DUL_DP = ['hasDataValue', 'hasEventDate', 'hasIntervalDate', 'hasParameterDataValue', 'hasRegionDataValue']
CE_TAGS = {'name', 'and', 'or', 'not', 'some', 'all', 'self', 'min', 'max', 'exact', 'card', 'minq'}
K = 'DOLCE.Kit'
CHK = '(by decide +kernel)'


def ce_n(x):
    """JSON lists back to the tuple form of the IR (old DUL IR included)."""
    if isinstance(x, list):
        if x and x[0] == 'inv' and len(x) == 2 and isinstance(x[1], str):
            return ('inv', x[1])
        if x and isinstance(x[0], str) and x[0] in CE_TAGS:
            k = x[0]
            if k in ('and', 'or'): return (k, [ce_n(c) for c in x[1]])
            if k == 'name': return ('name', x[1])
            if k == 'not': return ('not', ce_n(x[1]))
            if k in ('some', 'all'): return (k, ce_n(x[1]), ce_n(x[2]))
            if k == 'self': return ('self', ce_n(x[1]))
            if k in ('min', 'max', 'exact'): return (k, x[1], ce_n(x[2]), ce_n(x[3]))
            if k == 'card': return ('card', x[1], x[2])
            if k == 'minq': return ('minq', x[1], x[2], ce_n(x[3]))
        return [ce_n(c) for c in x]
    return x


def ax_n(a):
    t = a[0]
    if t in ('sub', 'equiv'):
        lhs = a[1] if isinstance(a[1], str) else ce_n(a[1])[1]
        return (t, lhs, ce_n(a[2]))
    if t in ('dom', 'rng', 'ddom'): return (t, a[1], ce_n(a[2]))
    if t == 'subprop': return (t, ce_n(a[1]), ce_n(a[2]))
    if t == 'chain': return (t, [ce_n(p) for p in a[1]], a[2])
    if t == 'disj': return (t, list(a[1:]) if isinstance(a[1], str) else list(a[1]))
    return tuple(a)


class Gen:
    def __init__(self, N):
        self.N = N
        self.tps = set()          # properties needing a transposed copy
        self.els = set()          # matrices needing an edge-list witness
        self.partial_fallbacks = 0

    def unary(self, ce):
        """(mask expression, iff-lemma from mask bit to statement, or None) for a named class or a
        union of 2..5 named classes."""
        if ce[0] == 'name' and ce[1] not in ('Thing', 'Nothing'):
            return f"m_{ce[1]}", None
        if ce[0] == 'or' and 2 <= len(ce[1]) <= 5 and all(c[0] == 'name' and c[1] not in ('Thing', 'Nothing') for c in ce[1]):
            ms = [f"m_{c[1]}" for c in ce[1]]
            e = ms[-1]
            for m_ in reversed(ms[:-1]):
                e = f"({m_} ||| {e})"
            return e, f"{K}.or{len(ms)}"
        return None

    @staticmethod
    def fwd(cv, h):
        return f"({cv}.1 ({h}))" if cv else h

    @staticmethod
    def bwd(cv, h):
        return f"({cv}.2 ({h}))" if cv else h

    def sub(self, C, ce):
        """Proof of ∀ x, C x → ce, or None."""
        u = self.unary(ce)
        if u:
            return f"fun x h => {self.fwd(u[1], f'DUL.Kit.sub_named (n := N) (A := m_{C}) (B := {u[0]}) {CHK} x h')}"
        k = ce[0]
        if k == 'and':
            parts = [self.typed_sub(C, c) for c in ce[1]]
            return "fun x hx => ⟨" + ', '.join(f"{p} x hx" for p in parts) + "⟩"
        if k in ('some', 'all') and self.unary(ce[2]):
            P, (U, cv) = ce[1], self.unary(ce[2])
            inv = isinstance(P, tuple)
            R = f"rl_{P[1] if inv else P}"
            if k == 'some':
                lm = 'someInvL' if inv else 'someL'
                base = f"{K}.{lm} (n := N) (A := m_{C}) (R := {R}) (D := {U}) {CHK} {CHK} x hx"
                return f"fun x hx => ({base}).imp fun y hy => ⟨hy.1, {self.fwd(cv, 'hy.2')}⟩"
            lm = 'allInvL' if inv else 'allL'
            return f"fun x hx y hy => {self.fwd(cv, f'{K}.{lm} (n := N) (A := m_{C}) (R := {R}) (D := {U}) {CHK} x hx y hy')}"
        if k == 'not' and ce[1][0] == 'some' and self.unary(ce[1][2]):
            P, (U, cv) = ce[1][1], self.unary(ce[1][2])
            inv = isinstance(P, tuple)
            R = f"rl_{P[1] if inv else P}"
            lm = 'noneInvL' if inv else 'noneL'
            return (f"fun x hx hex => {K}.{lm} (n := N) (A := m_{C}) (R := {R}) (D := {U}) {CHK} x hx "
                    f"(hex.imp fun y hy => ⟨hy.1, {self.bwd(cv, 'hy.2')}⟩)")
        if k in ('min', 'minq') and not isinstance(ce[2], tuple) and ce[3][0] == 'name' and ce[3][1] != 'Thing' \
                and (k, ce[1]) in (('min', 2), ('min', 3), ('minq', 2)):
            lm = {('min', 2): 'min2L', ('min', 3): 'min3L', ('minq', 2): 'min2FlatL'}[(k, ce[1])]
            return f"{K}.{lm} (n := N) (A := m_{C}) (R := rl_{ce[2]}) (D := m_{ce[3][1]}) {CHK}"
        if k in ('max', 'exact') and not isinstance(ce[2], tuple) and ce[1] <= 4:
            n_, P, c = ce[1], ce[2], ce[3]
            if c == ('name', 'Thing'):
                lst = f"{K}.maxuL (n := N) (A := m_{C}) (R := rl_{P}) (k := {n_}) {CHK} x hx"
            elif c[0] == 'name':
                lst = f"{K}.maxqL (n := N) (A := m_{C}) (R := rl_{P}) (D := m_{c[1]}) (k := {n_}) {CHK} x hx"
            else:
                return None
            mx = f"{K}.fol{n_} ({lst})"
            if k == 'max':
                return f"fun x hx => {mx}"
            mn = self.sub(C, ('min', n_, P, c))
            return f"fun x hx => ⟨{self.typed(C, ('min', n_, P, c), mn)} x hx, {mx}⟩" if mn else None
        return None

    def typed(self, C, ce, pf):
        return f"(show ∀ x, {C} x → {tr(ce, 'x', Fresh())} from {pf})"

    def typed_sub(self, C, ce):
        """A proof of ∀ x, C x → ce with its type ascribed (decide +kernel if no template fits)."""
        pf = self.sub(C, ce)
        if pf is None:
            self.partial_fallbacks += 1
            pf = "by decide +kernel"
        return self.typed(C, ce, pf)

    def equiv(self, C, ce):
        """Proof of ∀ x, C x ↔ ce, or None."""
        u = self.unary(ce)
        if u:
            base = f"{K}.eq_mask (n := N) (C := m_{C}) (U := {u[0]}) {CHK}"
            return f"fun x => ({base} x).trans {u[1]}" if u[1] else base
        if ce[0] == 'some' and not isinstance(ce[1], tuple) and ce[2][0] == 'name' and ce[2][1] != 'Thing':
            P, D = ce[1], ce[2][1]
            return (f"fun x => ⟨{self.typed_sub(C, ce)} x, "
                    f"{K}.someRevL (n := N) (C := m_{C}) (R := rl_{P}) (D := m_{D}) {CHK} x⟩")
        if ce[0] == 'and' and len(ce[1]) == 2 and ce[1][0][0] == 'name' and ce[1][1][0] == 'some' \
                and not isinstance(ce[1][1][1], tuple) and ce[1][1][2][0] == 'name':
            A, P, D = ce[1][0][1], ce[1][1][1], ce[1][1][2][1]
            return (f"fun x => ⟨{self.typed_sub(C, ce)} x, fun h => "
                    f"{K}.andSomeRevL (n := N) (A := m_{A}) (C := m_{C}) (R := rl_{P}) (D := m_{D}) {CHK} x h.1 h.2⟩")
        return None

    def axiom(self, a):
        t = a[0]
        if t == 'sub': return self.sub(a[1], a[2])
        if t == 'equiv': return self.equiv(a[1], a[2])
        if t == 'disj':
            return f"DUL.Kit.disj_named (n := N) (A := m_{a[1][0]}) (B := m_{a[1][1]}) {CHK}"
        if t in ('dom', 'rng'):
            u = self.unary(a[2])
            if u:
                lm = 'domainL' if t == 'dom' else 'rangeL'
                return f"fun x y h => {self.fwd(u[1], f'{K}.{lm} (n := N) (R := rl_{a[1]}) (D := {u[0]}) {CHK} x y h')}"
            ce = a[2]
            if t == 'rng' and ce[0] == 'some' and not isinstance(ce[1], tuple) and self.unary(ce[2]):
                U, cv = self.unary(ce[2])
                self.els.add(f"rl_{a[1]}")
                return (f"fun x y h => ({K}.rangeSomeE (n := N) (R := rl_{a[1]}) (S := rl_{ce[1]}) (D := {U}) (ER := el_rl_{a[1]}) "
                        f"{CHK} {CHK} x y h).imp fun z hz => ⟨hz.1, {self.fwd(cv, 'hz.2')}⟩")
            return None
        if t == 'subprop':
            P, Q = a[1], a[2]
            ip, iq = isinstance(P, tuple), isinstance(Q, tuple)
            bp, bq = (P[1] if ip else P), (Q[1] if iq else Q)
            if not ip and not iq:
                return f"{K}.subpropL (n := N) (R := rl_{bp}) (S := rl_{bq}) {CHK}"
            if ip and iq:
                return f"fun x y h => {K}.subpropL (n := N) (R := rl_{bp}) (S := rl_{bq}) {CHK} y x h"
            self.els.add(f"rl_{bp}")
            fl = f"{K}.flipE (n := N) (R := rl_{bp}) (S := rl_{bq}) (ER := el_rl_{bp}) {CHK}"
            return fl if not ip else f"fun x y h => {fl} y x h"
        if t == 'inv':
            self.els.update([f"rl_{a[1]}", f"rl_{a[2]}"])
            return (f"{K}.inverseE (n := N) (R := rl_{a[1]}) (S := rl_{a[2]}) (ER := el_rl_{a[1]}) "
                    f"(ES := el_rl_{a[2]}) {CHK} {CHK}")
        if t == 'trans':
            self.els.add(f"rl_{a[1]}")
            return f"{K}.chainE (n := N) (R := rl_{a[1]}) (S := rl_{a[1]}) (T := rl_{a[1]}) (ER := el_rl_{a[1]}) {CHK}"
        if t == 'sym':
            self.els.add(f"rl_{a[1]}")
            return f"{K}.flipE (n := N) (R := rl_{a[1]}) (S := rl_{a[1]}) (ER := el_rl_{a[1]}) {CHK}"
        if t in ('asym', 'refl', 'irrefl'):
            if t == 'asym':
                self.els.add(f"rl_{a[1]}")
                return f"{K}.asymmE (n := N) (R := rl_{a[1]}) (ER := el_rl_{a[1]}) {CHK}"
            lm = {'refl': 'reflL', 'irrefl': 'irreflL'}[t]
            return f"{K}.{lm} (n := N) (R := rl_{a[1]}) {CHK}"
        if t == 'func':
            return f"{K}.funcL (n := N) (R := rl_{a[1]}) {CHK}"
        if t == 'ifunc':
            p = a[1]
            self.tps.add(p)
            return (f"fun x y z h1 h2 => {K}.funcL (n := N) (R := tl_{p}) {CHK} z x y "
                    f"((tinv_{p} z x).mpr h1) ((tinv_{p} z y).mpr h2)")
        if t == 'chain':
            (P1, P2), T = a[1], a[2]
            i1, i2 = isinstance(P1, tuple), isinstance(P2, tuple)
            assert not (i1 and i2), a
            if i1:
                self.els.add(f"rl_{P1[1]}")
                return f"{K}.chainInv1E (n := N) (R := rl_{P1[1]}) (S := rl_{P2}) (T := rl_{T}) (ER := el_rl_{P1[1]}) {CHK}"
            if i2:
                self.tps.add(P2[1])
                self.els.add(f"rl_{P1}")
                return (f"fun x y z h1 h2 => {K}.chainE (n := N) (R := rl_{P1}) (S := tl_{P2[1]}) (T := rl_{T}) (ER := el_rl_{P1}) {CHK} "
                        f"x y z h1 ((tinv_{P2[1]} y z).mpr h2)")
            self.els.add(f"rl_{P1}")
            return f"{K}.chainE (n := N) (R := rl_{P1}) (S := rl_{P2}) (T := rl_{T}) (ER := el_rl_{P1}) {CHK}"
        if t == 'key':
            ks = a[2]
            lm = {2: 'key2L', 3: 'key3L'}[len(ks)]
            args = ' '.join(f"({v} := rl_{k})" for v, k in zip('PQR', ks))
            return f"{K}.{lm} (n := N) (C := m_{a[1]}) {args} {CHK}"
        if t in ('ddom', 'drng'):
            return "fun _ _ h => h.elim"
        if t == 'dsubprop':
            return "fun _ _ h => h"
        return None


def main():
    mod = json.load(open(sys.argv[1]))
    out, NS, INST = sys.argv[2], sys.argv[3], sys.argv[4]
    idxs = sys.argv[5].split(',')
    N = mod['n']
    CL, OP = list(mod['classes']), list(mod['rels'])
    with_dul = any(os.path.basename(f) in ('axiom_index.json', 'axiom_index_d0.json') for f in idxs)
    items = []
    for f in idxs:
        d = json.load(open(f))
        for its in d.get('groups', d).values():
            items += its
    mods = {'axiom_index_basic.json': 'DOLCE.Basic.Axioms', 'axiom_index_naryrel.json': 'DOLCE.NaryRel.Axioms',
            'axiom_index_epistemic.json': 'DOLCE.Epistemic.Axioms', 'axiom_index_bridge.json': 'Bridge.Axioms',
            'axiom_index.json': 'DUL.Axioms', 'axiom_index_d0.json': 'DUL.D0.Axioms'}
    imports = sorted({'DOLCE.Kit'} | {mods[os.path.basename(f)] for f in idxs})

    def mask(xs):
        v = 0
        for x in xs: v |= 1 << x
        return v

    def edgelist(rel, transpose=False):
        rows = [[] for _ in range(N)]
        for x, y in rel:
            if transpose: x, y = y, x
            rows[x].append(y)
        return '[' + ', '.join('[' + ', '.join(map(str, sorted(r))) + ']' for r in rows) + ']'

    def rowlist(rel, transpose=False):
        rows = [0] * N
        for x, y in rel:
            if transpose: x, y = y, x
            rows[x] |= 1 << y
        return '[' + ', '.join(f"0x{r:x}" if r else '0' for r in rows) + ']'

    g = Gen(N)
    body, fields, fallbacks = [], [], []
    for it in items:
        pf = g.axiom(ax_n(it['ax']))
        if pf is None:
            pf = "by decide +kernel"
            fallbacks.append(it['owl'])
        body.append(f"/-- `{it['owl']}` -/")
        body.append(f"theorem ax_{it['name']} : {it['stmt']} :=\n  {pf}")
        fields.append(it['name'])

    stem = out[:-len('.lean')]
    mod_name = stem.replace('/', '.')
    hdr = f"""/-
  A finite model of `{INST}` (AUTO-GENERATED by tools/gen_model2.py; do not edit).

  Domain: `Fin N`. A class is a bit mask; an object property is the list of its rows, and
  `p x y` is bit `y` of row `x`.{' Data properties are empty over the data domain `Unit`.' if with_dul else ''}
  Every axiom is discharged by the Lean kernel, through a template lemma of `DOLCE.Kit` (or
  `DUL.Kit`) plus a Boolean check, or by `decide +kernel` on the axiom itself.
-/
"""
    D = [hdr + ''.join(f"import {i}\n" for i in imports), f"namespace {NS}", "open DUL.Kit DOLCE.Kit\n",
         f"abbrev N : Nat := {N}", "abbrev E : Type := Fin N"]
    if with_dul:
        D.append("abbrev L : Type := Unit")
    D.append("\n/-! Class extensions -/")
    D += [f"def m_{c} : Nat := 0x{mask(mod['classes'][c]):x}" for c in CL]
    D.append("\n/-! Object property extensions, row by row -/")
    D += [f"def rl_{p} : List Nat := {rowlist(mod['rels'][p])}" for p in OP]
    D += [f"@[reducible] def {c} (x : E) : Prop := m_{c}.testBit x.val = true" for c in CL]
    D += [f"@[reducible] def {p} (x y : E) : Prop := (rw rl_{p} x.val).testBit y.val = true" for p in OP]
    if with_dul:
        D += [f"@[reducible] def {d} (_ : E) (_ : L) : Prop := False" for d in DUL_DP]
        D.append("@[reducible] def dateTime (_ : L) : Prop := True")
    for p in sorted(g.tps):
        g.els.update([f"tl_{p}", f"rl_{p}"])
    if g.els:
        D.append("\n/-! Edge lists (the set bits of each row), used as witnesses by edge-wise checks -/")
    for m in sorted(g.els):
        D.append(f"def el_{m} : List (List Nat) := {edgelist(mod['rels'][m[3:]], m.startswith('tl_'))}")
    if g.tps:
        D.append("\n/-! Transposed matrices, with the kernel-checked fact that they are the inverses -/")
    for p in sorted(g.tps):
        D.append(f"def tl_{p} : List Nat := {rowlist(mod['rels'][p], True)}")
        D.append(f"theorem tinv_{p} : ∀ x y : E, (rw tl_{p} x.val).testBit y.val = true ↔ (rw rl_{p} y.val).testBit x.val = true :=\n"
                 f"  {K}.inverseE (n := N) (R := tl_{p}) (S := rl_{p}) (ER := el_tl_{p}) (ES := el_rl_{p}) {CHK} {CHK}")
    D.append(f"\nend {NS}")
    os.makedirs(stem, exist_ok=True)
    for f in os.listdir(stem):
        if f.endswith('.lean'): os.remove(os.path.join(stem, f))
    open(os.path.join(stem, 'Defs.lean'), 'w').write("\n".join(D) + "\n")
    CH = 120
    chunks = [body[i:i + 2 * CH] for i in range(0, len(body), 2 * CH)]
    for i, ch in enumerate(chunks):
        open(os.path.join(stem, f'Axioms{i + 1}.lean'), 'w').write(
            f"/- Axioms of the model, part {i + 1} (AUTO-GENERATED by tools/gen_model2.py). -/\n"
            f"import {mod_name}.Defs\n\nnamespace {NS}\nopen DUL.Kit DOLCE.Kit\n\n-- the exact-cardinality proofs are large terms; elaboration needs more than the default budget\nset_option maxHeartbeats 1000000\n\n" + "\n".join(ch) + f"\n\nend {NS}\n")
    L = [hdr + f"import {mod_name}.Defs\n" + ''.join(f"import {mod_name}.Axioms{i + 1}\n" for i in range(len(chunks))),
         f"namespace {NS}", "open DUL.Kit DOLCE.Kit"]
    w = L.append
    w(f"\n/-- The finite model, as an instance of `{INST}`. -/")
    w(f"instance model : {INST} E{' L' if with_dul else ''} where")
    for c in CL + OP + (DUL_DP + ['dateTime'] if with_dul else []):
        w(f"  {c} := {NS}.{c}")
    for f in fields:
        w(f"  {f} := ax_{f}")
    w("\n/-! Every named class has an instance in the model. -/")
    for c in CL:
        w(f"theorem inhabited_{c} : ∃ x, {c} x := by decide +kernel")
    w(f"\nend {NS}")
    import re, glob
    here = os.path.dirname(os.path.abspath(__file__))
    sigs = {}
    for f in [os.path.join(here, '..', 'DUL', 'Signature.lean'), os.path.join(here, '..', 'DUL', 'D0', 'Signature.lean')] + \
            sorted(glob.glob(os.path.join(here, '..', 'DOLCE', '*', 'Signature.lean'))):
        ns = cls = None
        for line in open(f):
            m = re.match(r'namespace (\S+)', line)
            if m: ns = m.group(1)
            m = re.match(r'class (\S+)', line)
            if m: cls = m.group(1)
            m = re.match(r'  (\w+) : ', line)
            if m and cls and m.group(1) not in sigs: sigs[m.group(1)] = (f"{ns}.{cls}", ns.startswith('DUL'))
    TNS = INST.rsplit('.', 1)[0]
    ET = "(E : Type) (L : Type)" if with_dul else "(E : Type)"
    TA = "E L" if with_dul else "E"
    MA = f"{NS}.E, {NS}.L" if with_dul else f"{NS}.E"
    w(f"\nnamespace {TNS}\n")
    w(f"/-- The theory has a model. -/")
    w(f"theorem consistent : Nonempty (Σ {ET}, {INST} {TA}) :=\n  ⟨⟨{MA}, {NS}.model⟩⟩\n")
    w("/-! Satisfiability of each class: some model of the theory gives the class an instance. -/")
    for c in CL:
        sc, dl = sigs[c]
        la = " (L := L)" if dl else ""
        w(f"theorem satisfiable_{c} : ∃ {ET} (_ : {INST} {TA}) (x : E), {sc}.{c}{la} x :=\n"
          f"  ⟨{MA}, {NS}.model, {NS}.inhabited_{c}⟩")
    w(f"\nend {TNS}")
    open(out, 'w').write("\n".join(L) + "\n")
    print('axioms', len(fields), 'N', N, 'transposes', len(g.tps), 'decide fallbacks', len(fallbacks),
          'partial', g.partial_fallbacks, 'chunks', len(chunks))
    for f in fallbacks:
        print('  fallback:', f)


if __name__ == '__main__':
    main()
