# Epistemic sensing, causation and causality for DUL

`EpistemicCausal.ttl` (0.1, draft) is an extension module of DUL 4.7: 22 classes and 35 object properties. It does not change DUL.

| File | Content |
|---|---|
| `EpistemicCausal.ttl` | the module |
| `sosa-alignment.ttl` | optional alignment with W3C SOSA |
| `shapes.ttl` | SHACL constraints that OWL cannot state |
| `queries.rq` | competency questions |
| `tests/` | examples, expected entailments and non-entailments, data that must be rejected, test scripts |
| `../lean/EpistemicCausal/` | Lean translation, finite model, theorems |

## The three parts

| | Situation | Satisfies / includes | Example |
|---|---|---|---|
| **Epistemic stance** | `EpistemicStance`: agent, content, mode, time, evidence, assumptions | the content is a `Description` | Ada believes that the cup is hot |
| **Epistemic sensing** | `EpistemicSensing`: a stance whose evidence is a sensing event, with sensor, sensed entity and reported region | | according to thermometer 7, the cup was at 60° at noon |
| **Causation** | `Causation`: cause, effect, time. Also `MediatedCausation`, `Prevention`; `Enablement` is separate | satisfies a `CausalModel` | the brick made the window break |
| **Causality** | `Causality`: cause type, effect type, population | satisfies a `CausalModel` | smoking causes cancer |
| **Pearl's hierarchy** | `Association`, `Intervention`, `CounterfactualSituation` | satisfy associational, interventional and counterfactual claims | the barometer and the storm |

`CausalModel` is a `dul:Theory` made of `CausalMechanism`s, each with input and output `CausalVariable`s. An `InterventionalModel`
is the model after do(X = x).

The parts meet in one place: a `CausalClaim` can be the content of a stance, and associations or interventions can be its evidence.
So the module can represent, and `shapes.ttl` can detect, an interventional claim that rests only on observations.

## Design decisions

1. **A stance is about a description, not a situation.** A stance can be wrong, and then no situation satisfies its content. If the
   content is satisfied, DUL's `hasInScope` links the stance to the fact. This differs from the older `Conceptualization.owl`, where
   an agent `believes` or `knows` a situation: here, that is a stance whose content the situation satisfies.
2. **Sensing is not factive.** The reported region never becomes the region of the entity. Two sensors can disagree without
   inconsistency.
3. **A sensor alone has no stance.** The sensing event is an event. It gains an epistemic status when an agent (a person, an
   organization, a robot) takes it as evidence. The sensor and the agent can be the same.
4. **The law is a description, and its holding for two types is a situation.** In Lehmann and Gangemi's second paper, causality is only a
   description (a causality dependence). Here the description is the causal model, and `Causality` is the situation that satisfies it,
   with concepts in its setting. It needs no actual case.
5. **Causation is relative to a model** (Lehmann et al. 2004). The key is cause, effect and model.
6. **`causes` is not transitive**, `isCausallyUpstreamOf` is. In the 2004 paper, causation is closed under chains. We
   depart from it, because there are well-known counterexamples to transitivity.
7. **Causes are events or situations.** Situations cover omissions, which the 2004 account leaves out.
8. **Confounder, mediator and collider are not classes.** They are positions of a variable in one model, so they are queries.
9. **No causal strength.** A number such as 0.95 means nothing without the quantity that it estimates and the population.

If a causation `instantiatesCausality`, three-step property chains infer that the cause is classified by the cause type and the effect by the
effect type.

## Prior work, and what is new

- **SOSA/SSN.** The 2011 SSN had observations as `dul:Situation`, "contexts for interpreting incoming stimuli"; the 2017 standard made them
  `dul:Event`, acts of carrying out a procedure ([Haller et al.](https://www.semantic-web-journal.net/system/files/swj1804.pdf), 7.1.1).
  The [draft alignment for the 2023 edition](https://github.com/w3c/sdw-sosa-ssn/blob/gh-pages/ssn/rdf/ontology/alignments/sosa-dul.ttl) allows both.
  SOSA covers the act, its sensor, procedure and result. We found no treatment in it of who accepts a result, as what, and whether it is so.
- **Causation in DUL.** [Event-Model-F](https://arxiv.org/abs/2411.16609) (Scherp et al., K-CAP 2009) already has a causality pattern over DUL, with
  cause and effect as event types and a justification as a role of a description.
- **Pearl in an ontology pattern.** [Jaimini et al.](https://ceur-ws.org/Vol-3636/paper4.pdf) (WOP 2023) give a design pattern with treatment,
  mediator, outcome and effect weights, based on causal Bayesian networks. It has no alignment axioms to a foundational ontology, and
  leaves interventions and counterfactuals to the calculus.
- **Foundational accounts of causation** include Lehmann et al. on DOLCE and [Mizoguchi](https://arxiv.org/pdf/2307.07517) (achieves, prevents, allows,
  disallows).

So this is not the first ontology of causation, nor the first to use Pearl. We did not find another one that puts causal models,
interventions and counterfactuals, together with actual causation and the epistemic status of causal claims, under a foundational
ontology. This rests on a few web searches, not on a systematic review.

## What it does not do

- It does not compute effects. d-separation, identification and estimation are algorithms over a model. The module gives them their input.
- `AscertainedStance` (evidence, and a content that is satisfied) is weaker than knowledge: OWL cannot say that the evidence supports the content.
- The parts of the 2004 theory that compare values, such as energies or locations, are only described (`requiresCircumstance`). Quality changes as causes
  can use `dul:Transition`, with no dedicated class yet.
- Interpersonal causation (giving someone reasons, Hart and Honoré) is left to the Core Legal Ontology.
- `BackedCausalityShape` is approximate for chains of three or more mechanisms, as its comment explains.
- A situation can be neither true nor false in OWL, so nothing marks the events of a `CounterfactualSituation` as unreal. Its comment says how to avoid the problem.

## Verification

- OWL 2 DL together with DUL 4.7. The chain on `hasStanceTowards` makes `dul:conceptualizes` non-simple, so it can no longer have cardinality restrictions.
- HermiT 1.4.5: consistent, no unsatisfiable class, also merged with d0 and the Core Legal Ontology. The class hierarchy of DUL is unchanged.
  17 expected entailments hold, 15 unwanted ones do not, and 10 wrong data sets are inconsistent.
- Lean: consistent and every class satisfiable, in one finite model checked by the kernel. `lean/README.md` lists the theorems.

```sh
pip install rdflib pyshacl
python3 tests/run_tests.py                       # shapes and competency questions
(cd ../lean/tools/reasoners && mvn package dependency:copy-dependencies)
R=../lean/tools/reasoners/target; python3 tests/run_tests.py "$R/classes:$R/dependency/*"      # with HermiT
```
