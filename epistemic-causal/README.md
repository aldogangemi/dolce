# Epistemic sensing, causation and causality for DUL

`EpistemicCausal.ttl` (0.3, draft) is an extension module of DUL 4.7.1: 31 classes and 51 object properties.

| File | Content |
|---|---|
| `EpistemicCausal.ttl` | the module |
| `sosa-alignment.ttl` | optional alignment with W3C SOSA |
| `event-model-f-alignment.ttl`, `causal-pattern-alignment.ttl` | optional alignments with two earlier causality patterns |
| `mappings.rq` | translations of data from and to those patterns |
| `shapes.ttl` | SHACL constraints that OWL cannot state |
| `queries.rq` | competency questions |
| `tests/` | examples, expected entailments and non-entailments, data that must be rejected, test scripts |
| `../lean/EpistemicCausal/` | Lean translation, finite model, theorems |

## The three parts

| | Situation | Satisfies / includes | Example |
|---|---|---|---|
| **Epistemic stance** | `EpistemicStance`: agent, content, mode, time, evidence, assumptions | the content is a `Situation` (`Belief`) or a `Description` or `Concept` (`Assumption`) | Ada believes that the cup is hot; Jacques assumes that all swans are white |
| **Epistemic sensing** | `EpistemicSensing`: a stance in which an agent interprets the data of a `SensingEvent`: sensor, data, sensed entity, region | | the lab reads the voltage of thermometer 7 as "the cup is at 60°" |
| **Causation** | `Causation`: cause, effect, time. Also `MediatedCausation`, `Prevention`; `Enablement` and `Correlation` are separate | satisfies a `CausalModel` | the brick made the window break |
| **Causality** | `Causality`: cause type, effect type, population | satisfies a `CausalModel` | smoking causes cancer |
| **Pearl's hierarchy** | `Association`, `Intervention`, `CounterfactualSituation` | satisfy associational, interventional and counterfactual claims | the barometer and the storm |

`CausalModel` is a `dul:Theory` made of `CausalMechanism`s, each with input and output `CausalVariable`s. An `InterventionalModel`
is the model after do(X = x).

The parts meet in one place: a `CausalClaim`, or a causation or causality itself, can be the content of a stance, and associations or interventions can be its evidence.
So the module can represent, and `shapes.ttl` can detect, an interventional claim that rests only on observations.

`Causation` is to `Causality` what `Correlation` is to `Association`: the first of each pair is between particular events or situations, the
second between types. An `EffectWeight` can be given to a causation or a causality.

The binary short forms are `hasStanceTowards` (inferred from a stance), `believes`, `knows`, `assumes` and `adopts`.

## Design decisions

1. **Truth is irrelevant to a stance.** A situation that somebody believes, or has invented to deceive, is a situation like any other, even
   when it is false, and it satisfies its description according to that agent. The module has no class for true situations. Whether somebody
   takes a situation as the case, and why, is stated by the stances about it. The same holds for a `Causation`: it can be only claimed, or
   counterfactual.
2. **A stance about a description is an assumption; about a situation, a belief** (as in the comment of `dul:conceptualizes`). To assume the theory of a
   conspiracy is to use it for interpreting things; to believe in the conspiracy is to take a situation as the case. The two classes are defined by the
   content only. The short form `believes` is not inferred from a `Belief`, because a denial is a belief too (see 10).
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
9. **A weight needs an estimand.** A number such as 0.95 means nothing without the quantity that it measures, so each `EffectWeight` is
   parametrized by an `Estimand`, e.g. the total or the natural direct effect. The population is on the causality.
10. **Denying is a belief about a belief.** A `MetaBelief` is a belief about an epistemic stance, and a `Denial` is a meta-belief that denies another belief. The
    denier has a stance towards the denied belief, and none towards the situation. The denied belief need not be the case either, so nobody has to hold it.
11. **A counterfactual is about a causation.** Also on a meta-level, a `CounterfactualSituation` considers a causation against its missed effects, i.e. what would
    have taken place instead of its effect, in an interventional variant of its model. In more complex cases the effect stays and the cause
    changes (had Suzy not thrown her rock, Billy's would have broken the bottle), so the alternative causation can be included.
12. **Short forms carry a warning.** A binary relation obtained by projecting a situation loses its other arguments (mode, time, evidence, causal model).
    The comments of `believes`, `causes` and the others say which, and when to use the situation instead. The same is now in DUL for `isClassifiedBy`,
    `classifies` and `hasPart`.

The useful parts of [Conceptualization.owl](http://www.ontologydesignpatterns.org/ont/dul/Conceptualization.owl), which is not supported anymore, are taken over in
this namespace: `believes`, `knows`, `assumes`, `adopts` and `InternalRepresentation`. Their inverses are left out.

If a causation `instantiatesCausality`, three-step property chains infer that the cause is classified by the cause type and the effect by the
effect type.

## Prior work, and what is new

- **SOSA/SSN.** The 2011 SSN had observations as `dul:Situation`, "contexts for interpreting incoming stimuli"; the 2017 standard made them
  `dul:Event`, acts of carrying out a procedure ([Haller et al.](https://www.semantic-web-journal.net/system/files/swj1804.pdf), 7.1.1).
  The [draft alignment for the 2023 edition](https://github.com/w3c/sdw-sosa-ssn/blob/gh-pages/ssn/rdf/ontology/alignments/sosa-dul.ttl) allows both.
  SOSA covers the act, its sensor, procedure and result. We found no treatment in it of who accepts a result, as what, and whether it is so.
- **Causation in DUL: covered.** [Event-Model-F](https://arxiv.org/abs/2411.16609) (Scherp et al., K-CAP 2009) already has causality and correlation patterns over DUL, for
  events, with a justification.
- **Pearl in an ontology pattern: covered.** [Jaimini et al.](https://ceur-ws.org/Vol-3636/paper4.pdf) (WOP 2023) give a design pattern with treatment,
  mediator, outcome and effect weights, based on causal Bayesian networks. It has no alignment axioms to a foundational ontology, and
  leaves interventions and counterfactuals to the calculus.
- **Foundational accounts of causation** include Lehmann et al. on DOLCE and [Mizoguchi](https://arxiv.org/pdf/2307.07517) (achieves, prevents, allows,
  disallows).

So this is not the first ontology of causation, nor the first to use Pearl. We did not find another one that puts causal models,
interventions and counterfactuals, together with actual causation and the epistemic status of causal claims, under a foundational
ontology. This rests on a few web searches, not on a systematic review.

### How the two patterns are covered

Both are consistent with DUL 4.7.1 and with this module, so data that use them can be kept. They are aligned and not imported, for the reasons below.

| Event-Model-F | Here |
|---|---|
| `EventCausalitySituation` | subclass of `Causation` |
| event classified by a `Cause`, an `Effect` | `includesCause`, `includesEffect` |
| description classified by a `Justification` | `includesJustification`, or `satisfiesCausalModel` if it is a causal model |
| `EventCorrelationSituation`, `Correlate` | subclass of `Correlation`, `includesCorrelate` |
| several interpretations of one event | several causations with different models, and stances about them |

| Jaimini et al. | Here |
|---|---|
| `Causes` between concrete events | `Causation` |
| `Causes` between abstract events | `Causality` |
| `hasTreatment`, `hasOutcome`, `hasMediator` | `includesCause`, `includesEffect`, `includesIntermediary`, or `includesCauseType`, `includesEffectType`, `includesMediatorType` |
| `hasEffectWeight`; total, natural direct and indirect effects | `hasEffectWeight`; `Estimand` |
| `ofType` | sub-property of `dul:isClassifiedBy` |

- In Event-Model-F each causality pattern is satisfied by exactly one situation, and causes are only events. Here one causal model covers many cases, and
  situations can be causes. So its situations are a special case of ours, and not the other way round.
- The pattern of Jaimini et al. has one class for particular events and types. In DUL these are of different kinds, so each `Causes` goes to one of two classes. A
  `Causes` that mixes them is not translated.
- Its comments call the causal relation transitive, but no axiom does. A mediated cause is translated as a causation with its intermediary (cf. 6).
- An OWL chain from the classification of Event-Model-F to `includesCause` would take the module out of OWL 2 DL, so the translation is in SPARQL.
- The composition, participation, documentation and interpretation patterns of Event-Model-F are outside the scope of this module. They are also consistent with DUL 4.7.1.
- Neither repository states a licence, so their files are not copied here.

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
  40 expected entailments hold, 35 unwanted ones do not, and 13 wrong data sets are inconsistent.
- The alignments with the two patterns are consistent with their published files, in OWL 2 DL, with no unsatisfiable class. Data translated from them and back are
  recovered, except the justification, which the causal pattern does not have.
- Lean: consistent and every class satisfiable, in one finite model checked by the kernel. `lean/README.md` lists the theorems.

```sh
pip install rdflib pyshacl
python3 tests/run_tests.py                       # shapes and competency questions
(cd ../lean/tools/reasoners && mvn package dependency:copy-dependencies)
R=../lean/tools/reasoners/target; python3 tests/run_tests.py "$R/classes:$R/dependency/*"      # with HermiT
```

`tests/sosa_check.py` and `tests/patterns_check.py` check the alignments, given the published files of SOSA and of the two patterns.
