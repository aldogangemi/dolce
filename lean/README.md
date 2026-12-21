# DUL 4.4 and DOLCE-Zero 1.7 in Lean 4

A Lean 4 translation of `../DUL.owl` (DOLCE+DnS Ultralite 4.4) and `../d0.owl` (DOLCE-Zero 1.7,
as an extension of DUL). It includes kernel-checked finite models, derived theorems,
non-entailments, and two Lean-only mereology axioms.

The project uses Lean 4.33.0 and only Lean's core library, with no Mathlib. `lake build` takes
about 10 minutes, almost all of it spent checking the two models. On a machine with less than
16 GB of memory, build `DUL.Model` and `DUL.D0.Model` one at a time.

## What is translated

| | DUL 4.4 | d0 1.7 |
|---|---|---|
| Classes | 79 | 10 (prefixed `d0_`) |
| Object properties | 119 | 2 |
| Data properties | 5 | 0 |
| Logical axioms | 634 | 23 |

The translation uses the standard first-order reading of OWL 2 Direct Semantics. Each axiom is
one named field, and its docstring gives the axiom in OWL functional syntax. Labels and comments
are kept as docstrings on the vocabulary. The theories are typeclasses, not global `axiom`s:

```lean
class DUL.Theory (E : Type u) (L : outParam (Type v)) extends Taxonomy E L, Definitions E L, ...
class DUL.D0.TheoryD0 (E : Type u) (L : outParam (Type v)) extends DUL.Theory E L, TaxonomyD0 E L, ...
```

So every theorem is proved for an arbitrary model, and Lean's own logic gains no axioms.

**HasKey.** In OWL, `HasKey` applies only to named individuals. That covers DUL 4.4's two
3-place keys, on `Parthood` and `BeingAt`. Lean has no notion of "named", so its first-order
reading applies to all elements and is strictly stronger. These keys are therefore kept apart, in
`TheoryWithKeys` and `TheoryWithKeysD0`. All models below satisfy the keyed theories, so every
positive result also holds for the weaker OWL reading.

## Results (all kernel-checked)

| Result | Where |
|---|---|
| DUL 4.4 is consistent, and all 79 classes are satisfiable together in one 82-element model | `DUL.consistent`, `DUL.satisfiable_*`, `DUL/Model.lean` |
| DUL 4.4 + d0 is consistent, and all 89 classes are satisfiable together in one 100-element model | `DUL.D0.consistent`, `DUL.D0.satisfiable_*`, `DUL/D0/Model.lean` |
| HermiT-inferred subsumptions not asserted in DUL: `Entity ≡ Thing`, `Transition ⊑ TimeIndexedRelation` (now via `includesTime ⊑ includesEntity ⊑ isSettingFor`), `WorkflowExecution ⊑ PlanExecution`, `ObjectAggregate ⊑ Object` | `DUL/Theorems.lean` |
| Other DUL entailments: objects never overlap regions, every agent participates in an event, and more | `DUL/Theorems.lean` |
| d0 entailments: `Task ⊑ d0:Event`, `Situation ⊑ d0:Eventuality`, `d0:System ⊑ d0:CollectiveEntity`, `d0:CollectiveEntity ⊑ Object` | `DUL/D0/Theorems.lean` |
| d0 polysemy: d0 classes contain members from DUL categories that DUL declares disjoint. Examples: `d0:Eventuality` ∩ `Object` and ∩ `Event`, `d0:Location` ∩ `Abstract` and ∩ `Object`, `d0:Characteristic` ∩ `Abstract` and ∩ `Quality`, `d0:Activity` ∩ `Event` and ∩ `Object`. Each is shown consistent in the DUL + d0 model. | `DUL.D0Model.*` in `DUL/D0/Theorems.lean` |
| Not entailed by DUL: `hasProperPart` irreflexivity and `hasPart` antisymmetry (2-element countermodel) | `DUL/Independence.lean` |
| Lean-only extensions: `hasProperPart` irreflexive and `hasPart` antisymmetric. Both are consistent with DUL and with DUL + d0, and every class stays satisfiable. They imply that `hasPart` is a partial order and `hasProperPart` is asymmetric. | `DUL/Extensions.lean`, `DUL/ExtensionsSat.lean` |
| `associatedWithClosure`: the symmetric-transitive closure, available as a definition rather than an axiom | `DUL/Extensions.lean` |

`#print axioms` for these results lists only `propext` and `Quot.sound`. No proof uses `sorry`,
`Classical.choice` or `native_decide`, so Lean's compiler is not part of what you have to trust.

## How the models are checked

`DUL/Kit.lean` represents a class as a bit mask over `Fin n` and a property as an `n × n` bit
matrix, both plain natural numbers. Each axiom shape has a lemma that turns a Boolean check into
the first-order statement. The kernel evaluates these checks with its built-in big-number
arithmetic. Axioms with nested quantifiers use `decide +kernel`, with instances from the kit for
quantifiers over `Fin`.

The models are found by a deterministic chase (`tools/chase.py`). It starts from one seed element
per class. When a new witness is needed, it reuses an existing element if that causes no clash
with disjointness, asymmetry or cardinality; otherwise it creates a fresh element. The search only
proposes a model, and the Lean kernel then checks it independently. As a mutation test, removing a
single edge from a model makes the build fail on exactly the axioms that edge supports.

## Cross-checks

HermiT, run through owlready2 (`tools/hermit_*.py`), finds both DUL 4.4 and the merged DUL 4.4 +
d0 consistent, with no unsatisfiable classes. Lean proves every subsumption it infers that DUL
does not assert.

## Layout

```
DUL/Signature.lean, DUL/Axioms.lean        generated: DUL vocabulary and axioms
DUL/D0/Signature.lean, DUL/D0/Axioms.lean  generated: d0 vocabulary and axioms (extends DUL)
DUL/Model.lean, DUL/D0/Model.lean          generated: finite models, satisfiability theorems
DUL/PreorderModel.lean                     generated: 2-element countermodel
DUL/ExtensionsSat.lean                     generated: satisfiability under the extensions
DUL/Kit.lean                               hand-written: bit-vector model-checking lemmas
DUL/Theorems.lean, DUL/D0/Theorems.lean    hand-written: entailments, d0 polysemy
DUL/Independence.lean, DUL/Extensions.lean hand-written: non-entailments, Lean-only axioms
models/*.json                              the models found by the chase
axiom_index*.json                          every axiom: Lean name, OWL syntax, Lean statement
tools/                                     generators (Python, needs rdflib; HermiT scripts need owlready2 + Java)
```

## Regenerating after editing the OWL files

```sh
cd lean
sh tools/regenerate.sh      # rewrites all generated .lean files and models/*.json
lake build
```

Hand-written proofs refer to axioms by their generated names (see `axiom_index.json`). If an
axiom they use changes, the build reports the stale name, and that proof needs a small edit.
