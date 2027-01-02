"""Generate Lean 4 theories from OWL files read by owl_ir.py: the three DOLCE modules
(basic, n-ary relations, epistemic) and the DUL+d0 <-> DOLCE bridge.

Each module becomes <Dir>/Signature.lean (if it adds vocabulary) and <Dir>/Axioms.lean, with
one typeclass per group of axioms and a `Theory` class that extends the parent module's theory.
Names keep their IR prefixes (db_, dn_, de_; DUL names have none, d0 names d0_), so that DUL and
DOLCE vocabularies can live in one structure without clashes.

Usage: python3 tools/gen_lean.py MODULE   (MODULE in MODULES below; run from lean/)
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from owl_ir import OWLIR, owl, owl_axiom, pn, THING

DL = '../dolce-branches'      # the three DOLCE OWL files, as published by appliedontolab
MODULES = {
    'basic': dict(sfx='Db', ns='DOLCE.Basic', dir='DOLCE/Basic', srcs=[f'{DL}/DOLCEbasic.owl'], prev=[],
                  title='DOLCE-basic 3.5 (appliedontolab/DOLCE, OWL/DOLCEbasic.owl)',
                  src='https://w3id.org/DOLCE/OWL/DOLCEbasic',
                  sig_parent=None, th_parent=None, imports=[], data=False),
    'naryrel': dict(sfx='Dn', ns='DOLCE.NaryRel', dir='DOLCE/NaryRel', srcs=[f'{DL}/DOLCEnaryRel.owl'],
                    prev=[f'{DL}/DOLCEbasic.owl'],
                    title='DOLCE n-ary relations 4.5 (appliedontolab/DOLCE, OWL/DOLCEnaryRel.owl)',
                    src='https://w3id.org/DOLCE/OWL/DOLCEnaryRel',
                    sig_parent='DOLCE.Basic.SignatureDb E', th_parent='DOLCE.Basic.TheoryDb E',
                    imports=['DOLCE.Basic.Axioms'], data=False),
    'epistemic': dict(sfx='De', ns='DOLCE.Epistemic', dir='DOLCE/Epistemic', srcs=[f'{DL}/DOLCEepistemic.owl'],
                      prev=[f'{DL}/DOLCEbasic.owl', f'{DL}/DOLCEnaryRel.owl'],
                      title='DOLCE epistemic extension (appliedontolab/DOLCE, OWL/DOLCEepistemic.owl)',
                      src='https://w3id.org/DOLCE/OWL/DOLCEepistemic',
                      sig_parent='DOLCE.NaryRel.SignatureDn E', th_parent='DOLCE.NaryRel.TheoryDn E',
                      imports=['DOLCE.NaryRel.Axioms'], data=False),
    'bridge': dict(sfx='Br', ns='Bridge', dir='Bridge', srcs=['../DUL-DOLCE-bridge.ttl'],
                   prev=['../DUL.owl', '../d0.owl', f'{DL}/DOLCEbasic.owl', f'{DL}/DOLCEnaryRel.owl',
                         f'{DL}/DOLCEepistemic.owl'],
                   title='Bridge axioms between DUL 4.7.1 + d0 1.8 and the DOLCE branches (../DUL-DOLCE-bridge.ttl)',
                   src='../DUL-DOLCE-bridge.ttl',
                   sig_parent='DUL.D0.SignatureD0 E L, DOLCE.Epistemic.SignatureDe E',
                   th_parent='DUL.D0.TheoryD0 E L, DOLCE.Epistemic.TheoryDe E',
                   imports=['DUL.D0.Axioms', 'DOLCE.Epistemic.Axioms'], data=True,
                   keys_parent='DUL.D0.TheoryWithKeysD0 E L'),
}

# Framester 1.9.5 and its imports (../framester). Data values live in `Framester.Literal`.
FR = '../framester'
FS_SRC = {
    'fspatterns': [f'{FR}/{x}.ttl' for x in ('situation', 'semiotics')],
    'fsskos': [f'{FR}/skos.rdf'], 'fswordnet': [f'{FR}/wn.ttl'], 'fsframenet': [f'{FR}/fn.ttl'],
    'fslexica': [f'{FR}/vn.ttl', f'{FR}/prep.ttl', f'{FR}/own2dul.ttl', f'{FR}/pb.ttl',
                 f'{FR}/metanet.ttl'],
    'fscore': [f'{FR}/framester.owl'],
}
_parts = ['fspatterns', 'fsskos', 'fswordnet', 'fsframenet', 'fslexica']
_mods = {
    'fspatterns': ('Cp', 'Patterns', 'The semiotics pattern, with the situation pattern it imports', 'http://www.ontologydesignpatterns.org/cp/owl/'),
    'fsskos': ('Sk', 'Skos', 'SKOS core', 'http://www.w3.org/2004/02/skos/core'),
    'fswordnet': ('Wn', 'WordNet', 'Framester WordNet 3.0 schema', 'https://w3id.org/framester/wn/wn30/schema/'),
    'fsframenet': ('Fn', 'FrameNet', 'Framester FrameNet schema (tbox)', 'https://w3id.org/framester/framenet/tbox/'),
    'fslexica': ('Lx', 'Lexica', 'VerbNet 3.1, Preposition Project, OntoWordNet-to-DUL, PropBank and MetaNet schemas',
                 'https://w3id.org/framester/vn/schema/, https://w3id.org/framester/prep/prepont/, '
                 'http://www.ontologydesignpatterns.org/ont/own3/own2dul.owl, https://w3id.org/framester/schema/propbank/, '
                 'https://w3id.org/framester/metanet/schema/'),
}
for _m, (_sfx, _d, _t, _src) in _mods.items():
    MODULES[_m] = dict(sfx=_sfx, ns=f'Framester.{_d}', dir=f'Framester/{_d}', srcs=FS_SRC[_m], prev=[], title=_t, src=_src,
                       sig_parent=None, th_parent=None, imports=[], data=False, framester=True, prior=['axiom_index.json'])
MODULES['fscore'] = dict(
    sfx='Fs', ns='Framester.Core', dir='Framester/Core', srcs=FS_SRC['fscore'],
    prev=['../DUL.owl', '../d0.owl'] + sum((FS_SRC[m] for m in _parts), []),
    title='Framester schema 1.9.5, with DUL 4.7.1 and d0 1.8', src='https://w3id.org/framester/schema/',
    sig_parent=', '.join(f"Framester.{_mods[m][1]}.Signature{_mods[m][0]} E" for m in _parts)
    + ', DUL.D0.SignatureD0 E Framester.Literal',
    th_parent=', '.join(f"Framester.{_mods[m][1]}.Theory{_mods[m][0]} E" for m in _parts)
    + ', DUL.D0.TheoryD0 E Framester.Literal',
    imports=[f"Framester.{_mods[m][1]}.Axioms" for m in _parts] + ['DUL.D0.Axioms'], data=False, framester=True,
    keys_parent='DUL.D0.TheoryWithKeysD0 E Framester.Literal',
    prior=['axiom_index.json', 'axiom_index_d0.json'] + [f'axiom_index_{m}.json' for m in _parts])

# The Core Legal Ontology and its two extensions (../clo), over DUL 4.7.1. CLO imports DUL only; d0 is
# added in the joint theory (CLO/Joint.lean, hand-written).
CL = '../clo'
MODULES['clocore'] = dict(
    sfx='Cl', ns='CLO.Core', dir='CLO/Core', srcs=[f'{CL}/corelegal.owl'], prev=['../DUL.owl'],
    title='Core Legal Ontology 8.7 (aldogangemi/corelegalontology, corelegal.owl), over DUL 4.7.1',
    src='http://www.ontologydesignpatterns.org/ont/clo/corelegal.owl',
    sig_parent='DUL.Signature E L', th_parent='DUL.Theory E L', imports=['DUL.Axioms'], data=True,
    prior=['axiom_index.json', 'axiom_index_d0.json'])
for _m, _sfx, _d, _f, _t in (('clopositions', 'Np', 'Positions', 'normativepositions', 'CLO Normative Positions 8.2'),
                             ('cloili', 'Li', 'Ili', 'legalili', 'CLO Legal ILI 8.3')):
    MODULES[_m] = dict(
        sfx=_sfx, ns=f'CLO.{_d}', dir=f'CLO/{_d}', srcs=[f'{CL}/{_f}.owl'], prev=['../DUL.owl', f'{CL}/corelegal.owl'],
        title=f'{_t} (aldogangemi/corelegalontology, {_f}.owl)', src=f'http://www.ontologydesignpatterns.org/ont/clo/{_f}.owl',
        sig_parent='CLO.Core.SignatureCl E L', th_parent='CLO.Core.TheoryCl E L', imports=['CLO.Core.Axioms'], data=True,
        prior=['axiom_index.json', 'axiom_index_d0.json', 'axiom_index_clocore.json'])

MODULES['epicausal'] = dict(
    sfx='Ec', ns='EpistemicCausal', dir='EpistemicCausal', srcs=['../epistemic-causal/EpistemicCausal.ttl'], prev=['../DUL.owl'],
    title='EpistemicCausal 0.3 (epistemic sensing, causation, causality), over DUL 4.7.1',
    src='http://www.ontologydesignpatterns.org/ont/epistemiccausal/EpistemicCausal.owl',
    sig_parent='DUL.Signature E L', th_parent='DUL.Theory E L', imports=['DUL.Axioms'], data=True,
    keys_parent='DUL.TheoryWithKeys E L', prior=['axiom_index.json', 'axiom_index_d0.json'])

# ArCo Core 2.0 (../arco), with the part of OntoPiA it builds on and the alignment to DUL 4.7.1 and d0 1.8.
# Core is split: `arcocore` has the axioms that the published file and the proposed fixes share, `arcopub` those only
# in the published file, `arcofix` those only in the fixed one. Data values live in `Framester.Literal`.
AR = '../arco'
_ext, _pub, _fix = f'{AR}/sources/ontopia-extract.ttl', f'{AR}/sources/core.owl', f'{AR}/core-fixed.owl'
_aidx = ['axiom_index.json', 'axiom_index_d0.json']
MODULES['arcoonto'] = dict(
    sfx='Op', ns='ArCo.OntoPiA', dir='ArCo/OntoPiA', srcs=[_ext], prev=[], framester=True, data=False, prior=_aidx,
    title='The part of OntoPiA that ArCo Core builds on: l0 0.8, RO 0.3, and terms of TI 0.8 and COV 0.12',
    src='https://w3id.org/italia/onto/', sig_parent=None, th_parent=None, imports=[])
MODULES['arcocore'] = dict(
    sfx='Ac', ns='ArCo.Core', dir='ArCo/Core', srcs=[_pub], prev=[_ext], common=[_ext, _fix], framester=True, data=False,
    title='ArCo Core 2.0, without the axioms that the proposed fixes change', src='https://w3id.org/arco/ontology/core',
    sig_parent='ArCo.OntoPiA.SignatureOp E', th_parent='ArCo.OntoPiA.TheoryOp E', imports=['ArCo.OntoPiA.Axioms'],
    prior=_aidx + ['axiom_index_arcoonto.json'])
for _m, _sfx, _d, _s, _p, _t in (
        ('arcopub', 'Pb', 'Published', _pub, _fix, 'ArCo Core 2.0 as published: the axioms that the proposed fixes change'),
        ('arcofix', 'Fx', 'Proposed', _fix, _pub, 'ArCo Core 2.0 with the proposed fixes (../arco/core-fixes.patch): the changed axioms')):
    MODULES[_m] = dict(
        sfx=_sfx, ns=f'ArCo.{_d}', dir=f'ArCo/{_d}', srcs=[_s], prev=[_ext, _p], framester=True, data=False, title=_t, src=_s,
        sig_parent='ArCo.Core.SignatureAc E', th_parent='ArCo.Core.TheoryAc E', imports=['ArCo.Core.Axioms'],
        prior=_aidx + ['axiom_index_arcoonto.json', 'axiom_index_arcocore.json'])
MODULES['arcodul'] = dict(
    sfx='Al', ns='ArCo.Align', dir='ArCo/Align', srcs=[f'{AR}/arco-core-dul.ttl'], prev=['../DUL.owl', '../d0.owl', _ext, _pub],
    framester=True, data=False, title='Alignment of ArCo Core to DUL 4.7.1 and d0 1.8', src='../arco/arco-core-dul.ttl',
    sig_parent='DUL.D0.SignatureD0 E Framester.Literal, ArCo.Core.SignatureAc E',
    th_parent='DUL.D0.TheoryD0 E Framester.Literal, ArCo.Core.TheoryAc E', imports=['DUL.D0.Axioms', 'ArCo.Core.Axioms'],
    prior=_aidx + [f'axiom_index_arco{_x}.json' for _x in ('onto', 'core', 'pub', 'fix')])


class Fresh:
    def __init__(self): self.i = 0
    def __call__(self):
        self.i += 1
        return f"y{self.i}"


def pexp(P, a, b):
    return f"{P[1]} {b} {a}" if isinstance(P, tuple) else f"{P} {a} {b}"


def tr(ce, x, fr):
    k = ce[0]
    if k == 'name':
        return {'Thing': 'True', 'Nothing': 'False'}.get(ce[1], f"{ce[1]} {x}")
    if k == 'and': return '(' + ' ∧ '.join(tr(c, x, fr) for c in ce[1]) + ')'
    if k == 'or': return '(' + ' ∨ '.join(tr(c, x, fr) for c in ce[1]) + ')'
    if k == 'not': return f"¬ {tr(ce[1], x, fr)}"
    if k == 'some':
        y = fr()
        return f"(∃ {y}, {pexp(ce[1], x, y)} ∧ {tr(ce[2], y, fr)})"
    if k == 'all':
        y = fr()
        return f"(∀ {y}, {pexp(ce[1], x, y)} → {tr(ce[2], y, fr)})"
    if k == 'self': return pexp(ce[1], x, x)
    if k == 'dsome':
        y = fr()
        return f"(∃ {y}, {ce[1]} {x} {y} ∧ {drange(ce[2], y)})"
    if k == 'dall':
        y = fr()
        return f"(∀ {y}, {ce[1]} {x} {y} → {drange(ce[2], y)})"
    if k == 'dexact':
        y, a, b = fr(), fr(), fr()
        m = lambda v: f"({ce[1]} {x} {v} ∧ {drange(ce[2], v)})"
        return f"((∃ {y}, {ce[1]} {x} {y} ∧ {drange(ce[2], y)}) ∧ (∀ {a} {b}, {m(a)} → {m(b)} → {a} = {b}))"
    if k == 'min': return minform(ce, x, fr)
    if k == 'minq':        # DUL/d0 IR (ir.py): flat form
        n, P, c = ce[1], ce[2], ce[3]
        ys = [fr() for _ in range(n)]
        neq = [f"{ys[i]} ≠ {ys[j]}" for i in range(n) for j in range(i + 1, n)]
        mem = [f"{P} {x} {y} ∧ {tr(c, y, fr)}" for y in ys]
        return f"(∃ {' '.join(ys)}, " + ' ∧ '.join(neq + mem) + ")"
    if k == 'max': return maxform(ce, x, fr)
    if k == 'exact': return f"({minform(ce, x, fr)} ∧ {maxform(ce, x, fr)})"
    raise ValueError(ce)


def drange(d, v):
    """A data range as a predicate on `Framester.Literal`."""
    if d[0] == 'lits':
        return '(' + ' ∨ '.join(f'{v} = .str "{s}"' for s in d[1]) + ')'
    return f"{'rdfs' if d[1] == 'Literal' else 'xsd'}_{d[1]} {v}"


def member(P, c, x, y, fr):
    return pexp(P, x, y) if c == THING else f"({pexp(P, x, y)} ∧ {tr(c, y, fr)})"


def minform(ce, x, fr):
    """At least n: nested, so that a decision procedure can prune: ∃ y1, m y1 ∧ ∃ y2, m y2 ∧ y2 ≠ y1 ∧ ..."""
    n, P, c = ce[1], ce[2], ce[3]
    ys = [fr() for _ in range(n)]
    s = 'True'
    for i in reversed(range(n)):
        neq = ''.join(f" ∧ {ys[i]} ≠ {ys[j]}" for j in range(i))
        s = f"∃ {ys[i]}, {member(P, c, x, ys[i], fr)}{neq} ∧ {s}" if i < n - 1 else \
            f"∃ {ys[i]}, {member(P, c, x, ys[i], fr)}{neq}"
    return f"({s})"


def maxform(ce, x, fr):
    """At most n: among any n+1 members, two are equal."""
    n, P, c = ce[1], ce[2], ce[3]
    ys = [fr() for _ in range(n + 1)]
    hyps = ' → '.join(member(P, c, x, y, fr) for y in ys)
    eqs = ' ∨ '.join(f"{ys[i]} = {ys[j]}" for i in range(n + 1) for j in range(i + 1, n + 1))
    return f"(∀ {' '.join(ys)}, {hyps} → ({eqs}))"


def cename(ce):
    k = ce[0]
    if k == 'name': return ce[1]
    if k == 'and': return '_and_'.join(cename(c) for c in ce[1])
    if k == 'or': return '_or_'.join(cename(c) for c in ce[1])
    if k == 'not': return 'not_' + cename(ce[1])
    if k in ('some', 'all', 'self'):
        P = ce[1]
        p = f"inv_{P[1]}" if isinstance(P, tuple) else P
        return {'some': 'some', 'all': 'only', 'self': 'self'}[k] + f"_{p}" + ('' if k == 'self' else '_' + cename(ce[2]))
    if k in ('dsome', 'dexact', 'dall'):
        return f"{dict(dsome='some', dexact='exactly1', dall='only')[k]}_{ce[1]}_{ce[2][1] if ce[2][0] == 'dt' else 'enum'}"
    P = ce[2]
    p = f"inv_{P[1]}" if isinstance(P, tuple) else P
    tag = {'min': 'atLeast', 'max': 'atMost', 'exact': 'exactly'}[k]
    return f"{tag}{ce[1]}_{p}" + ('' if ce[3] == THING else '_' + cename(ce[3]))


def pname(P):
    return f"inv_{P[1]}" if isinstance(P, tuple) else P


GDOC = {
    'Taxonomy': 'SubClassOf axioms (named and anonymous superclasses).',
    'Definitions': 'EquivalentClasses and DisjointUnion axioms (necessary and sufficient conditions).',
    'Disjointness': 'DisjointClasses, AllDisjointClasses and DisjointUnion axioms, pairwise.',
    'DomainRange': 'ObjectPropertyDomain and ObjectPropertyRange axioms.',
    'PropertyHierarchy': 'SubObjectPropertyOf axioms, including sub-properties of inverses.',
    'Inverses': 'InverseObjectProperties axioms.',
    'PropertyCharacteristics': 'Transitive, symmetric, asymmetric, reflexive, irreflexive, functional and inverse-functional properties.',
    'Chains': 'Property chain inclusions.',
    'DataProperties': 'Data property domains, ranges and functionality.',
    'Keys': 'HasKey axioms (first-order reading).',
}


def axioms_of(srcs, prev, common=None):
    """Axioms of srcs not already in prev, expanded into named Lean fields."""
    ir = OWLIR(srcs)
    seen = set()
    if prev:
        pir = OWLIR(prev)
        seen = {repr(a) for a in pir.ax}
        seen_pairs = {tuple(sorted(p)) for a in pir.ax if a[0] == 'disj'
                      for p in [(x, y) for i, x in enumerate(a[1]) for y in a[1][i + 1:]]}
    else:
        pir, seen_pairs = None, set()
    keep = {repr(a) for a in OWLIR(common).ax} if common else None
    out = []
    pairs = set(seen_pairs)
    for a in ir.ax:
        if repr(a) in seen or (keep is not None and repr(a) not in keep):
            continue
        if a[0] == 'disj':
            for i, x in enumerate(a[1]):
                for y in a[1][i + 1:]:
                    if (x, y) not in pairs:
                        pairs.add((x, y))
                        out.append(('disj', [x, y]))
        else:
            out.append(a)
    return ir, pir, out


def build(mod):
    M = MODULES[mod]
    ir, pir, axs = axioms_of(M['srcs'], M['prev'], M.get('common'))
    known = set(pir.classes + pir.oprops + pir.dprops) if pir else set()
    classes = [c for c in ir.classes if c not in known and c != 'Thing']
    oprops = [p for p in ir.oprops if p not in known]
    dprops = [p for p in ir.dprops if p not in known]
    assert M.get('framester') or not dprops, 'no new data properties expected'
    groups = {g: [] for g in GDOC}
    used = set()
    order = list(MODULES)
    prior = [f"axiom_index_{m}.json" for m in order[:order.index(mod)]]
    if mod == 'bridge':
        prior += ['axiom_index.json', 'axiom_index_d0.json']
    if 'prior' in M:
        prior = M['prior']
    for f in prior:
        d = json.load(open(f))
        for items in d.get('groups', d).values():
            used.update(i['name'] for i in items)
    chain_ct = {}
    for u in used:
        if '_chain' in u:
            q, _, k = u.rpartition('_chain')
            if k.isdigit(): chain_ct[q] = max(chain_ct.get(q, 0), int(k))

    def add(grp, name, a, stmt):
        base, i = name, 2
        while name in used:
            name = f"{base}_{i}"; i += 1
        used.add(name)
        groups[grp].append(dict(name=name, owl=owl_axiom(a), stmt=stmt, ax=a))

    for a in axs:
        t, fr = a[0], Fresh()
        if t == 'sub':
            C, ce = a[1], a[2]
            if ce == THING: continue
            if C[0] != 'name':
                add('Taxonomy', f"{cename(C)}_sub_{cename(ce)}", a, f"∀ x, {tr(C, 'x', fr)} → {tr(ce, 'x', fr)}")
                continue
            add('Taxonomy', f"{C[1]}_sub_{cename(ce)}", a, f"∀ x, {C[1]} x → {tr(ce, 'x', fr)}")
        elif t == 'equiv':
            C, ce = a[1], a[2]
            assert C[0] == 'name'
            add('Definitions', f"{C[1]}_def", a, f"∀ x, {C[1]} x ↔ {tr(ce, 'x', fr)}")
        elif t == 'disj':
            x, y = a[1]
            add('Disjointness', f"{x}_disj_{y}", a, f"∀ x, {x} x → {y} x → False")
        elif t == 'dom':
            add('DomainRange', f"{a[1]}_domain", a, f"∀ x y, {a[1]} x y → {tr(a[2], 'x', fr)}")
        elif t == 'rng':
            add('DomainRange', f"{a[1]}_range", a, f"∀ x y, {a[1]} x y → {tr(a[2], 'y', fr)}")
        elif t == 'subprop':
            add('PropertyHierarchy', f"{pname(a[1])}_sub_{pname(a[2])}", a,
                f"∀ x y, {pexp(a[1], 'x', 'y')} → {pexp(a[2], 'x', 'y')}")
        elif t == 'inv':
            add('Inverses', f"{a[1]}_inv_{a[2]}", a, f"∀ x y, {a[1]} x y ↔ {a[2]} y x")
        elif t == 'trans':
            add('PropertyCharacteristics', f"{a[1]}_trans", a, f"∀ x y z, {a[1]} x y → {a[1]} y z → {a[1]} x z")
        elif t == 'sym':
            add('PropertyCharacteristics', f"{a[1]}_symm", a, f"∀ x y, {a[1]} x y → {a[1]} y x")
        elif t == 'asym':
            add('PropertyCharacteristics', f"{a[1]}_asymm", a, f"∀ x y, {a[1]} x y → ¬ {a[1]} y x")
        elif t == 'refl':
            add('PropertyCharacteristics', f"{a[1]}_refl", a, f"∀ x, {a[1]} x x")
        elif t == 'irrefl':
            add('PropertyCharacteristics', f"{a[1]}_irrefl", a, f"∀ x, ¬ {a[1]} x x")
        elif t == 'func':
            add('PropertyCharacteristics', f"{a[1]}_func", a, f"∀ x y z, {a[1]} x y → {a[1]} x z → y = z")
        elif t == 'ifunc':
            add('PropertyCharacteristics', f"{a[1]}_ifunc", a, f"∀ x y z, {a[1]} x z → {a[1]} y z → x = y")
        elif t == 'chain':
            ps, q = a[1], a[2]
            chain_ct[q] = chain_ct.get(q, 0) + 1
            if len(ps) == 3:
                add('Chains', f"{q}_chain{chain_ct[q]}", a, f"∀ x y z w, {pexp(ps[0], 'x', 'y')} → "
                    f"{pexp(ps[1], 'y', 'z')} → {pexp(ps[2], 'z', 'w')} → {q} x w")
                continue
            assert len(ps) == 2
            add('Chains', f"{q}_chain{chain_ct[q]}", a,
                f"∀ x y z, {pexp(ps[0], 'x', 'y')} → {pexp(ps[1], 'y', 'z')} → {q} x z")
        elif t == 'pdisj':
            add('Disjointness', f"{a[1]}_pdisj_{a[2]}", a, f"∀ x y, {a[1]} x y → ¬ {a[2]} x y")
        elif t == 'key':
            C, ps = a[1], a[2]
            hyp = ' → '.join(f"{p} a v{i} → {p} b v{i}" for i, p in enumerate(ps))
            vs = ' '.join(f"v{i}" for i in range(len(ps)))
            add('Keys', f"{C}_key", a, f"∀ a b {vs}, {C} a → {C} b → {hyp} → a = b")
        elif t == 'pequiv':
            add('PropertyHierarchy', f"{pname(a[1])}_equiv_{pname(a[2])}", a,
                f"∀ x y, {pexp(a[1], 'x', 'y')} ↔ {pexp(a[2], 'x', 'y')}")
        elif t == 'ddom':
            add('DataProperties', f"{a[1]}_domain", a, f"∀ x v, {a[1]} x v → {tr(a[2], 'x', fr)}")
        elif t == 'drng':
            add('DataProperties', f"{a[1]}_range", a, f"∀ x v, {a[1]} x v → {drange(('dt', a[2]), 'v')}")
        elif t == 'dsubprop':
            add('DataProperties', f"{a[1]}_sub_{a[2]}", a, f"∀ x v, {a[1]} x v → {a[2]} x v")
        elif t == 'dfunc':
            add('DataProperties', f"{a[1]}_func", a, f"∀ x v w, {a[1]} x v → {a[1]} x w → v = w")
        else:
            raise ValueError(a)
    groups = {g: v for g, v in groups.items() if v}
    return M, ir, classes, oprops, dprops, groups


def docstr(ir, name):
    lab, com = ir.doc.get(name, (name, ''))
    txt = f"**{lab}**" + (("\n\n" + com.strip()) if com.strip() else "")
    txt = txt.replace('-/', '- /').replace('/-', '/ -')
    return "/-- " + txt + " -/"


def emit(mod):
    M, ir, classes, oprops, dprops, groups = build(mod)
    if M.get('framester') and not M['imports']:
        M = dict(M, imports=['Framester.Literal'])
    NS, D, X = M['ns'], M['dir'], M['sfx']
    opn = "open Framester (Literal rdfs_Literal xsd_int xsd_boolean)\n" if M.get('framester') and not NS.startswith('Framester') else ''
    data = M['data']
    params = "(E : Type u) (L : outParam (Type v))" if data else "(E : Type u)"
    args = "E L" if data else "E"
    hdr = f"""/-
  {M['title']} in Lean 4.
  AUTO-GENERATED by tools/gen_lean.py. Do not edit by hand.
  Source: {M['src']}
-/
"""
    os.makedirs(D, exist_ok=True)
    imports = ''.join(f"import {i}\n" for i in M['imports'])
    has_sig = bool(classes or oprops)
    if has_sig:
        sig = [hdr, imports, f"namespace {NS}\n", "universe u v\n",
               "/-- The vocabulary this module adds: one unary predicate per OWL class and one binary\n"
               "predicate per object property, over the domain `E`. -/",
               f"class Signature{X} {params}" + (f" extends {M['sig_parent']}" if M['sig_parent'] else '') + " where"]
        sig.append("  -- Classes")
        for c in classes:
            sig.append("\n".join(("  " + l).rstrip() for l in docstr(ir, c).split("\n")))
            sig.append(f"  {c} : E → Prop")
        sig.append("  -- Object properties")
        for p in oprops:
            sig.append("\n".join(("  " + l).rstrip() for l in docstr(ir, p).split("\n")))
            sig.append(f"  {p} : E → E → Prop")
        if dprops:
            sig.append("  -- Data properties")
        for p in dprops:
            sig.append("\n".join(("  " + l).rstrip() for l in docstr(ir, p).split("\n")))
            sig.append(f"  {p} : E → Framester.Literal → Prop")
        sig.append(f"\nend {NS}\n")
        open(os.path.join(D, 'Signature.lean'), 'w').write('\n'.join(sig))
        sigref = f"{NS}.Signature{X} {args}"
        ax_imports = f"import {D.replace('/', '.')}.Signature\n"
    else:
        sigref = M['sig_parent']
        ax_imports = imports
    axs = [hdr, ax_imports, f"namespace {NS}\n{opn}", "universe u v\n"]
    for g, items in groups.items():
        axs.append(f"/-- {GDOC[g]} ({len(items)} axioms) -/")
        axs.append(f"class {g}{X} {params} extends {sigref} where")
        for it in items:
            axs.append(f"  /-- `{it['owl']}` -/")
            axs.append(f"  {it['name']} : {it['stmt']}")
        axs.append("")
    core = [g for g in groups if g != 'Keys']
    parents = ([M['th_parent']] if M['th_parent'] else []) + [f"{NS}.{g}{X} {args}" for g in core]
    axs.append("/-- The theory of this module, including the modules it builds on. -/")
    axs.append(f"class Theory{X} {params} extends\n    " + ', '.join(parents))
    if M.get('keys_parent'):
        axs.append("\n/-- The theory together with DUL's HasKey axioms" + (" and its own" if 'Keys' in groups else "") + ", read first-order. -/")
        own = f", {NS}.Keys{X} {args}" if 'Keys' in groups else ''
        axs.append(f"class TheoryWithKeys{X} {params} extends {NS}.Theory{X} {args}, {M['keys_parent']}{own}")
    axs.append(f"\nend {NS}\n")
    open(os.path.join(D, 'Axioms.lean'), 'w').write('\n'.join(axs))
    idx = {g: [dict(it, ax=it['ax']) for it in items] for g, items in groups.items()}
    json.dump(dict(module=mod, ns=NS, sfx=X, classes=classes, oprops=oprops, groups=idx,
              **({'dprops': dprops, 'untyped': sorted(ir.untyped_classes + ir.untyped_props),
                  'trivial_top': ir.trivial_top} if M.get('framester') else {})),
              open(f"axiom_index_{mod}.json", 'w'), indent=1)
    print(mod, {g: len(v) for g, v in groups.items()}, 'classes', len(classes), 'oprops', len(oprops))


if __name__ == '__main__':
    for m in sys.argv[1:]:
        emit(m)
