# Epistemic sensing, causation and causality for DUL

`EpistemicCausal.ttl` (0.2, draft) is an extension module of DUL 4.7.1: 26 classes and 43 object properties.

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
| **Epistemic stance** | `EpistemicStance`: agent, content, mode, time, evidence, assumptions | the content is a `Situation` (`Belief`) or a `Description` or `Concept` (`Assumption`) | Ada believes that the cup is hot; Jacques assumes that all swans are white |
| **Epistemic sensing** | `EpistemicSensing`: a stance in which an agent interprets the data of a `SensingEvent`: sensor, data, sensed entity, region | | the lab reads the voltage of thermometer 7 as "the cup is at 60°" |
| **Causation** | `Causation`: cause, effect, time. Also `MediatedCausation`, `Prevention`; `Enablement` is separate | satisfies a `CausalModel` | the brick made the window break |
| **Causality** | `Causality`: cause type, effect type, population | satisfies a `CausalModel` | smoking causes cancer |
| **Pearl's hierarchy** | `Association`, `Intervention`, `CounterfactualSituation` | satisfy associational, interventional and counterfactual claims | the barometer and the storm |

`CausalModel` is a `dul:Theory` made of `CausalMechanism`s, each with input and output `CausalVariable`s. An `InterventionalModel`
is the model after do(X = x).

The parts meet in one place: a `CausalClaim`, or a causation or causality itself, can be the content of a stance, and associations or interventions can be its evidence.
So the module can represent, and `shapes.ttl` can detect, an interventional claim that rests only on observations.

The binary short forms are `hasStanceTowards` (inferred from a stance), `believes`, `knows`, `assumes` and `adopts`.

## Design decisions

1. **Truth is irrelevant to a stance.** A situation that somebody believes, or has invented to deceive, is a situation like any other, even
   when it is false, and it satisfies its description according to that agent. The module has no class for true situations. Whether somebody
   takes a situation as the case, and why, is stated by the stances about it. The same holds for a `Causation`: it can be only claimed, or
   counterfactual.
2. **A stance about a description is an assumption; about a situation, a belief** (as in the comment of `dul:conceptualizes`). To assume the theory of a
   conspiracy is to use it for interpreting things; to believe in the conspiracy is to take a situation as the case. The two classes are defined by the
   content only. The mode says the rest, so disbelief is a `Belief` whose mode is denying, while the short form `believes` is only for what the agent accepts.
3. **Sensors provide data, agents interpret them.** The sensing event yields data and has no epistemic status. An agent assigns a region to the
   data, perhaps under an assumption such as a calibration. The region never becomes the region of the entity. Two agents can read the same data
   differently, and two sensors can disagree, without inconsistency. The same entity can be a sensor and an agent, and agents can embed sensors.
4. **The law is a description, and its holding for two types is a situation.** In Lehmann and Gangemi's second paper, causality is only a
   description (a causality dependence). Here the description is the causal model, and `Causality` is the situation that satisfies it,
   with concepts in its setting. It needs no actual case.
5. **Causation is relative to a model** (Lehmann et al. 2004). The key is cause, effect and model.
6. **`causes` is not transitive**, `isCausallyUpstreamOf` is. In the 2004 paper, causation is closed under chains. We
   depart from it, because there are well-known counterexamples to transitivity.
7. **Causes are events or situations.** Situations cover omissions, which the 2004 account leaves out.
8. **Confounder, mediator and collider are not classes.** They are positions of a variable in one model, so they are queries.
9. **No causal strength.** A number such as 0.95 means nothing without the quantity that it estimates and the population.

The useful parts of [Conceptualization.owl](http://www.ontologydesignpatterns.org/ont/dul/Conceptualization.owl), which is not supported anymore, are taken over in
this namespace: `believes`, `knows`, `assumes`, `adopts` and `InternalRepresentation`. Their inverses are left out.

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
- It does not say which situations are the case, nor whether evidence is good. `EvidencedStance` only says that the holder has some.
- DUL's own short forms are inferred from situations whether or not these are the case. A `dul:Classification` that somebody made up still makes
  `dul:isClassifiedBy` hold, and a `Causation` makes `causes` hold. Read them as "in some situation". `dul:Attribution` has no such inference, so
  a false attribution of 60° to the cup does not give the cup that region.
- The parts of the 2004 theory that compare values, such as energies or locations, are only described (`requiresCircumstance`). Quality changes as causes
  can use `dul:Transition`, with no dedicated class yet.
- Interpersonal causation (giving someone reasons, Hart and Honoré) is left to the Core Legal Ontology.
- `BackedCausalityShape` is approximate for chains of three or more mechanisms, as its comment explains.

## Verification

- OWL 2 DL together with DUL 4.7.1. The chains on `hasStanceTowards` and `assumes` make `dul:conceptualizes` non-simple, so it can no longer have cardinality restrictions.
- HermiT 1.4.5: consistent, no unsatisfiable class, also merged with d0 and the Core Legal Ontology. The class hierarchy of DUL is unchanged.
  30 expected entailments hold, 25 unwanted ones do not, and 11 wrong data sets are inconsistent.
- Lean: consistent and every class satisfiable, in one finite model checked by the kernel. `lean/README.md` lists the theorems.

```sh
pip install rdflib pyshacl
python3 tests/run_tests.py                       # shapes and competency questions
(cd ../lean/tools/reasoners && mvn package dependency:copy-dependencies)
R=../lean/tools/reasoners/target; python3 tests/run_tests.py "$R/classes:$R/dependency/*"      # with HermiT
```
