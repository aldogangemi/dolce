"""Generate DUL/Signature.lean and DUL/Axioms.lean from DUL.owl."""
import sys, os, re, textwrap
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ir import IR

ir = IR(sys.argv[1])
out = sys.argv[2]
MODE = sys.argv[3] if len(sys.argv) > 3 else 'dul'          # 'dul' or 'd0'
BASE_INDEX = sys.argv[4] if len(sys.argv) > 4 else None     # DUL axiom_index.json, for d0
VERSION = sys.argv[5] if len(sys.argv) > 5 else ''
CLASSES = [c for c in ir.classes if c != 'Thing']
OP, DP = ir.oprops, ir.dprops


def docstr(name):
    lab, com = ir.doc.get(name, (name, ''))
    txt = f"**{lab}**" + (("\n\n" + com.strip()) if com.strip() else "")
    txt = txt.replace('-/', '- /').replace('/-', '/ -')
    return "/-- " + txt + " -/"


class Fresh:
    def __init__(self): self.i = 0
    def __call__(self):
        self.i += 1
        return f"y{self.i}"


def pexp(p, a, b):
    if isinstance(p, tuple):
        assert p[0] == 'inv'
        return f"{p[1]} {b} {a}"
    return f"{p} {a} {b}"


def tr(ce, x, fr):
    k = ce[0]
    if k == 'name':
        return 'True' if ce[1] == 'Thing' else f"{ce[1]} {x}"
    if k == 'and':
        return '(' + ' ∧ '.join(tr(c, x, fr) for c in ce[1]) + ')'
    if k == 'or':
        return '(' + ' ∨ '.join(tr(c, x, fr) for c in ce[1]) + ')'
    if k == 'some':
        y = fr()
        return f"(∃ {y}, {ce[1]} {x} {y} ∧ {tr(ce[2], y, fr)})"
    if k == 'all':
        y = fr()
        return f"(∀ {y}, {ce[1]} {x} {y} → {tr(ce[2], y, fr)})"
    if k == 'self':
        return f"{ce[1]} {x} {x}"
    if k == 'card':
        assert ce[1] == 1
        y, z = fr(), fr()
        return f"(∃ {y}, {ce[2]} {x} {y} ∧ ∀ {z}, {ce[2]} {x} {z} → {z} = {y})"
    if k == 'minq':
        n, p, c = ce[1], ce[2], ce[3]
        ys = [fr() for _ in range(n)]
        neq = [f"{ys[i]} ≠ {ys[j]}" for i in range(n) for j in range(i + 1, n)]
        mem = [f"{p} {x} {y} ∧ {tr(c, y, fr)}" for y in ys]
        return f"(∃ {' '.join(ys)}, " + ' ∧ '.join(neq + mem) + ")"
    raise ValueError(ce)


def cename(ce):
    k = ce[0]
    if k == 'name': return ce[1]
    if k == 'and': return '_and_'.join(cename(c) for c in ce[1])
    if k == 'or': return '_or_'.join(cename(c) for c in ce[1])
    if k == 'some': return f"some_{ce[1]}_{cename(ce[2])}"
    if k == 'all': return f"only_{ce[1]}_{cename(ce[2])}"
    if k == 'self': return f"self_{ce[1]}"
    if k == 'card': return f"exactly{ce[1]}_{ce[2]}"
    if k == 'minq': return f"atLeast{ce[1]}_{ce[2]}_{cename(ce[3])}"


def owl(ce):
    k = ce[0]
    if k == 'name': return ce[1]
    if k == 'and': return '(' + ' ⊓ '.join(owl(c) for c in ce[1]) + ')'
    if k == 'or': return '(' + ' ⊔ '.join(owl(c) for c in ce[1]) + ')'
    if k == 'some': return f"∃{ce[1]}.{owl(ce[2])}"
    if k == 'all': return f"∀{ce[1]}.{owl(ce[2])}"
    if k == 'self': return f"∃{ce[1]}.Self"
    if k == 'card': return f"(= {ce[1]} {ce[2]})"
    if k == 'minq': return f"(≥ {ce[1]} {ce[2]}.{owl(ce[3])})"


def pname(p):
    return f"inv({p[1]})" if isinstance(p, tuple) else p


groups = {g: [] for g in ['Taxonomy', 'Definitions', 'Disjointness', 'DomainRange',
                          'PropertyHierarchy', 'Inverses', 'PropertyCharacteristics',
                          'Chains', 'DataProperties', 'Keys']}
used = set()
if BASE_INDEX:
    import json as _j
    for _g, _items in _j.load(open(BASE_INDEX)).items():
        used.update(i['name'] for i in _items)


CUR = [None]
def add(grp, name, owltext, stmt):
    base = name
    i = 2
    while name in used:
        name = f"{base}_{i}"; i += 1
    used.add(name)
    groups[grp].append((name, owltext, stmt, CUR[0]))


chain_ct = {}
for a in ir.ax:
    t = a[0]
    CUR[0] = a
    fr = Fresh()
    if t == 'sub':
        C, ce = a[1], a[2]
        if C == 'Thing':
            continue
        if ce == ('name', 'Thing'):
            continue
        add('Taxonomy', f"{C}_sub_{cename(ce)}", f"SubClassOf({C} {owl(ce)})", f"∀ x, {C} x → {tr(ce, 'x', fr)}")
    elif t == 'equiv':
        C, ce = a[1], a[2]
        add('Definitions', f"{C}_def", f"EquivalentClasses({C} {owl(ce)})", f"∀ x, {C} x ↔ {tr(ce, 'x', fr)}")
    elif t == 'disj':
        add('Disjointness', f"{a[1]}_disj_{a[2]}", f"DisjointClasses({a[1]} {a[2]})", f"∀ x, {a[1]} x → {a[2]} x → False")
    elif t == 'dom':
        add('DomainRange', f"{a[1]}_domain", f"ObjectPropertyDomain({a[1]} {owl(a[2])})", f"∀ x y, {a[1]} x y → {tr(a[2], 'x', fr)}")
    elif t == 'rng':
        add('DomainRange', f"{a[1]}_range", f"ObjectPropertyRange({a[1]} {owl(a[2])})", f"∀ x y, {a[1]} x y → {tr(a[2], 'y', fr)}")
    elif t == 'subprop':
        add('PropertyHierarchy', f"{a[1]}_sub_{a[2]}", f"SubObjectPropertyOf({a[1]} {a[2]})", f"∀ x y, {a[1]} x y → {a[2]} x y")
    elif t == 'inv':
        add('Inverses', f"{a[1]}_inv_{a[2]}", f"InverseObjectProperties({a[1]} {a[2]})", f"∀ x y, {a[1]} x y ↔ {a[2]} y x")
    elif t == 'trans':
        add('PropertyCharacteristics', f"{a[1]}_trans", f"TransitiveObjectProperty({a[1]})", f"∀ x y z, {a[1]} x y → {a[1]} y z → {a[1]} x z")
    elif t == 'sym':
        add('PropertyCharacteristics', f"{a[1]}_symm", f"SymmetricObjectProperty({a[1]})", f"∀ x y, {a[1]} x y → {a[1]} y x")
    elif t == 'asym':
        add('PropertyCharacteristics', f"{a[1]}_asymm", f"AsymmetricObjectProperty({a[1]})", f"∀ x y, {a[1]} x y → ¬ {a[1]} y x")
    elif t == 'refl':
        add('PropertyCharacteristics', f"{a[1]}_refl", f"ReflexiveObjectProperty({a[1]})", f"∀ x, {a[1]} x x")
    elif t in ('func', 'ifunc', 'irrefl'):
        raise NotImplementedError(t)
    elif t == 'chain':
        ps, q = a[1], a[2]
        chain_ct[q] = chain_ct.get(q, 0) + 1
        assert len(ps) == 2
        add('Chains', f"{q}_chain{chain_ct[q]}",
            f"SubObjectPropertyOf(ObjectPropertyChain({' '.join(pname(p) for p in ps)}) {q})",
            f"∀ x y z, {pexp(ps[0], 'x', 'y')} → {pexp(ps[1], 'y', 'z')} → {q} x z")
    elif t == 'key':
        C, ps = a[1], a[2]
        hyp = ' → '.join(f"{p} a v{i} → {p} b v{i}" for i, p in enumerate(ps))
        vs = ' '.join(f"v{i}" for i in range(len(ps)))
        add('Keys', f"{C}_key", f"HasKey({C} () ({' '.join(ps)}))",
            f"∀ a b {vs}, {C} a → {C} b → {hyp} → a = b")
    elif t == 'ddom':
        add('DataProperties', f"{a[1]}_domain", f"DataPropertyDomain({a[1]} {owl(a[2])})", f"∀ x v, {a[1]} x v → {tr(a[2], 'x', fr)}")
    elif t == 'drng':
        add('DataProperties', f"{a[1]}_range", f"DataPropertyRange({a[1]} xsd:{a[2]})", f"∀ x v, {a[1]} x v → {a[2]} v")
    elif t == 'dsubprop':
        add('DataProperties', f"{a[1]}_sub_{a[2]}", f"SubDataPropertyOf({a[1]} {a[2]})", f"∀ x v, {a[1]} x v → {a[2]} x v")
    else:
        raise ValueError(a)

if MODE == 'dul':
    NS, SUBDIR, TITLE, SRC = 'DUL', 'DUL', f'DOLCE+DnS Ultralite (DUL) {VERSION} in Lean 4.', 'http://www.ontologydesignpatterns.org/ont/dul/DUL.owl'
    SIGPARENT, THPARENT, KEYPARENT, IMPORT = '', '', '', ''
else:
    NS, SUBDIR, TITLE, SRC = 'DUL.D0', 'DUL/D0', f'DOLCE-Zero (d0) {VERSION} in Lean 4, as an extension of DUL.', 'http://www.ontologydesignpatterns.org/ont/d0.owl'
    SIGPARENT, THPARENT, IMPORT = ' extends DUL.Signature E L', 'DUL.Theory E L, ', 'import DUL.Axioms\n'
MODPFX = SUBDIR.replace('/', '.')
SIGNAME = 'Signature' if MODE == 'dul' else 'SignatureD0'
SFX = '' if MODE == 'dul' else 'D0'
HDR = f"""/-
  {TITLE}
  AUTO-GENERATED by gen_theory.py. Do not edit by hand.
  Source ontology: {SRC}
-/
"""
# ---------- Signature ----------
sig = [HDR, IMPORT, f"namespace {NS}\n", "universe u v\n",
       "/-- The non-logical vocabulary of DUL: one unary predicate per OWL class,\n"
       "one binary predicate per object property, one predicate per data property\n"
       "(relating entities to literal values of type `L`), and the datatype `xsd:dateTime`\n"
       "as a predicate on literals. `E` is the object domain, `L` the data domain. -/",
       f"class {SIGNAME} (E : Type u) (L : outParam (Type v)){SIGPARENT} where"]
sig.append("  -- Classes")
for c in CLASSES:
    sig.append("\n".join(("  " + l).rstrip() for l in docstr(c).split("\n")))
    sig.append(f"  {c} : E → Prop")
sig.append("  -- Object properties")
for p in OP:
    sig.append("\n".join(("  " + l).rstrip() for l in docstr(p).split("\n")))
    sig.append(f"  {p} : E → E → Prop")
sig.append("  -- Data properties")
for p in DP:
    sig.append("\n".join(("  " + l).rstrip() for l in docstr(p).split("\n")))
    sig.append(f"  {p} : E → L → Prop")
sig.append("  -- Datatypes")
for d in ir.datatypes:
    sig.append(f"  /-- The XML Schema datatype `xsd:{d}`, as a predicate on the data domain. -/")
    sig.append(f"  {d} : L → Prop")
sig.append(f"\nend {NS}\n")
os.makedirs(os.path.join(out, SUBDIR), exist_ok=True)
open(os.path.join(out, SUBDIR, 'Signature.lean'), 'w').write('\n'.join(sig))

# ---------- Axioms ----------
GDOC = {
    'Taxonomy': 'SubClassOf axioms (named and anonymous superclasses).',
    'Definitions': 'EquivalentClasses axioms (necessary and sufficient conditions).',
    'Disjointness': 'DisjointClasses axioms.',
    'DomainRange': 'ObjectPropertyDomain and ObjectPropertyRange axioms.',
    'PropertyHierarchy': 'SubObjectPropertyOf axioms.',
    'Inverses': 'InverseObjectProperties axioms.',
    'PropertyCharacteristics': 'Transitive, symmetric, asymmetric and reflexive properties.',
    'Chains': 'Property chain inclusions.',
    'DataProperties': 'Data property domains, ranges and hierarchy.',
    'Keys': 'HasKey axioms, read first-order (applied to all elements, not only named individuals as in OWL 2). '
            'This is strictly stronger than the OWL semantics, so it is kept out of `Theory` and only in `TheoryWithKeys`.',
}
axs = [HDR, f"import {MODPFX}.Signature\n" + IMPORT, f"namespace {NS}\n", "universe u v\n"]
groups = {g: v for g, v in groups.items() if v}
for gname, items in groups.items():
    axs.append(f"/-- {GDOC[gname]} ({len(items)} axioms) -/")
    axs.append(f"class {gname}{SFX} (E : Type u) (L : outParam (Type v)) extends {NS}.{SIGNAME} E L where")
    for name, o, stmt, _ in items:
        axs.append(f"  /-- `{o}` -/")
        axs.append(f"  {name} : {stmt}")
    axs.append("")
core = [g for g in groups if g != 'Keys']
axs.append("/-- The theory: every logical axiom of the source except HasKey. -/")
axs.append(f"class Theory{SFX} (E : Type u) (L : outParam (Type v)) extends\n    " + THPARENT + ', '.join(f"{NS}.{g}{SFX} E L" for g in core))
axs.append("\n/-- The theory together with the first-order reading of the HasKey axioms. -/")
keys = [f"{NS}.Keys{SFX} E L"] if 'Keys' in groups else []
if MODE != 'dul': keys.append("DUL.Keys E L")
axs.append(f"class TheoryWithKeys{SFX} (E : Type u) (L : outParam (Type v)) extends " + ', '.join([f"{NS}.Theory{SFX} E L"] + keys))
axs.append(f"\nend {NS}\n")
open(os.path.join(out, SUBDIR, 'Axioms.lean'), 'w').write('\n'.join(axs))

import json
json.dump({g: [dict(name=n, owl=o, stmt=st, ax=a) for n, o, st, a in items] for g, items in groups.items()},
          open(os.path.join(out, ('axiom_index.json' if MODE == 'dul' else 'axiom_index_d0.json')), 'w'), indent=1)
print({g: len(v) for g, v in groups.items()}, 'total', sum(len(v) for v in groups.values()))
