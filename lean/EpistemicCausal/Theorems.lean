/-
  What the EpistemicCausal module entails, in every model (over DUL 4.7.1). Hand-written.
-/
import EpistemicCausal.Axioms

namespace EpistemicCausal.Theorems
universe u v
variable {E : Type u} {L : Type v} [EpistemicCausal.TheoryEc E L]
open DUL.Signature DUL.PropertyHierarchy DUL.Inverses DUL.Chains
open EpistemicCausal.SignatureEc EpistemicCausal.TaxonomyEc EpistemicCausal.DefinitionsEc EpistemicCausal.DisjointnessEc
open EpistemicCausal.DomainRangeEc EpistemicCausal.PropertyCharacteristicsEc EpistemicCausal.PropertyHierarchyEc EpistemicCausal.ChainsEc

/-- Every stance is a belief, about a situation, or an assumption, about a description or a concept. -/
theorem belief_or_assumption (s : E) (h : ec_EpistemicStance (L := L) s) :
    ec_Belief (L := L) s ∨ ec_Assumption (L := L) s := by
  obtain ⟨c, hc, h1⟩ := ec_EpistemicStance_sub_some_ec_includesContent_Description_or_Concept_or_Situation s h
  rcases h1 with h1 | h1 | h1
  · exact .inr ((ec_Assumption_def s).2 ⟨h, c, hc, .inl h1⟩)
  · exact .inr ((ec_Assumption_def s).2 ⟨h, c, hc, .inr h1⟩)
  · exact .inl ((ec_Belief_def s).2 ⟨h, c, hc, h1⟩)

/-- A meta-belief is a belief, because a stance is a situation. -/
theorem metabelief_is_belief (s : E) (h : ec_MetaBelief (L := L) s) : ec_Belief (L := L) s := by
  obtain ⟨hs, b, hb, hB⟩ := (ec_MetaBelief_def s).1 h
  exact (ec_Belief_def s).2 ⟨hs, b, hb, DUL.Taxonomy.TimeIndexedRelation_sub_Situation b (ec_EpistemicStance_sub_TimeIndexedRelation b hB)⟩

/-- **A denial is a belief about a belief.** It is a meta-belief, a meta-belief is a belief, and what it is about is not itself. -/
theorem denial_is_metabelief (s : E) (h : ec_Denial (L := L) s) :
    ec_MetaBelief (L := L) s ∧ ec_Belief (L := L) s ∧ ∃ b, ec_Belief (L := L) b ∧ ec_includesContent (L := L) s b ∧ b ≠ s := by
  obtain ⟨hs, b, hb, hB⟩ := (ec_Denial_def s).1 h
  have hc := ec_includesDeniedBelief_sub_ec_includesContent s b hb
  have hE := ((ec_Belief_def b).1 hB).1
  have hm : ec_MetaBelief (L := L) s := (ec_MetaBelief_def s).2 ⟨hs, b, hc, hE⟩
  exact ⟨hm, metabelief_is_belief s hm, b, hB, hc, fun e => ec_includesDeniedBelief_irrefl s (e ▸ hb)⟩

/-- A counterfactual situation is about a causation, which is in its setting, and not about itself. -/
theorem counterfactual_about_causation (s : E) (h : ec_CounterfactualSituation (L := L) s) :
    ∃ c, ec_Causation (L := L) c ∧ isSettingFor (L := L) s c ∧ c ≠ s := by
  obtain ⟨c, hc, hC⟩ := ec_CounterfactualSituation_sub_some_ec_includesConsideredCausation_ec_Causation s h
  exact ⟨c, hC, ec_includesConsideredCausation_sub_isSettingFor s c hc, fun e => ec_includesConsideredCausation_irrefl s (e ▸ hc)⟩

/-- If the content of a stance is a description, whatever situation satisfies it is in the scope of the stance. Nothing
follows about the holder's belief in that situation: `Independence.assuming_is_not_believing`. -/
theorem scope_of_assumption (s d f : E) (hd : ec_includesContent (L := L) s d) (hf : isSatisfiedBy (L := L) d f) :
    hasInScope (L := L) s f :=
  hasInScope_chain1 s d f (ec_includesContent_sub_isSettingFor s d hd) hf

/-- Every sensing is an evidenced stance, whose holder conceptualizes its content. -/
theorem sensing_gives_stance (s : E) (h : ec_EpistemicSensing (L := L) s) :
    ec_EvidencedStance (L := L) s ∧
    ∃ a c : E, Agent (L := L) a ∧ ec_hasStanceTowards (L := L) a c ∧ conceptualizes (L := L) a c := by
  have hs := ec_EpistemicSensing_sub_ec_EpistemicStance s h
  obtain ⟨e, he, hE⟩ := ec_EpistemicSensing_sub_some_ec_includesSensingEvent_ec_SensingEvent s h
  obtain ⟨a, ha, hA⟩ := ec_EpistemicStance_sub_some_ec_includesStanceHolder_Agent s hs
  obtain ⟨c, hc, _⟩ := ec_EpistemicStance_sub_some_ec_includesContent_Description_or_Concept_or_Situation s hs
  have := ec_hasStanceTowards_chain1 a s c ha hc
  exact ⟨(ec_EvidencedStance_def s).2 ⟨hs, e, ec_includesSensingEvent_sub_ec_includesEvidence s e he, DUL.Taxonomy.Event_sub_Entity e (ec_SensingEvent_sub_Event e hE)⟩,
    a, c, hA, this, ec_hasStanceTowards_sub_conceptualizes a c this⟩

/-- Whoever relies on an assumption in a stance has a stance towards that assumption too. -/
theorem relied_on_is_assumed (s a d : E) (ha : ec_includesStanceHolder (L := L) s a) (hd : ec_includesAssumption (L := L) s d) :
    ec_assumes (L := L) a d ∧ ec_hasStanceTowards (L := L) a d :=
  have h := ec_assumes_chain1 a s d ha hd
  ⟨h, ec_assumes_sub_ec_hasStanceTowards a d h⟩

/-- **From causality to its cases.** If a causation instantiates a causality, the cause is classified by the cause type
and the effect by the effect type, and the cause causes and precedes the effect. -/
theorem case_of_causality (s k c e x y : E) (hk : ec_instantiatesCausality (L := L) s k)
    (hc : ec_includesCause (L := L) s c) (he : ec_includesEffect (L := L) s e)
    (hx : ec_includesCauseType (L := L) k x) (hy : ec_includesEffectType (L := L) k y) :
    isClassifiedBy (L := L) c x ∧ isClassifiedBy (L := L) e y ∧ ec_causes (L := L) c e ∧ precedes (L := L) c e := by
  have h := ec_causes_chain1 c s e hc he
  exact ⟨isClassifiedBy_chain2 c s k x hc hk hx, isClassifiedBy_chain3 e s k y he hk hy, h,
    ec_isCausallyUpstreamOf_sub_precedes c e (ec_causes_sub_ec_isCausallyUpstreamOf c e h)⟩

/-- In one causation the cause and the effect are different. -/
theorem cause_ne_effect (s c e : E) (hc : ec_includesCause (L := L) s c) (he : ec_includesEffect (L := L) s e) : c ≠ e := by
  rintro rfl; exact ec_includesCause_pdisj_ec_includesEffect s c hc he

/-- **Seeing is not doing.** A situation that satisfies an interventional claim is a causality or an intervention. An
observational association is never an intervention, so if it satisfies such a claim, it is itself a causality. -/
theorem association_settles_only_as_causality (c a : E) (hc : ec_InterventionalClaim (L := L) c)
    (ha : ec_Association (L := L) a) (h : isSatisfiedBy (L := L) c a) : ec_Causality (L := L) a :=
  (ec_InterventionalClaim_sub_only_isSatisfiedBy_ec_Causality_or_ec_Intervention c hc a h).elim id
    fun hi => (ec_Association_disj_ec_Intervention a ha hi).elim

/-- **Relativity.** Two causations with the same cause and effect are the same if they share a causal model
(first-order reading of the key). -/
theorem same_causation {E : Type u} {L : Type v} [EpistemicCausal.TheoryWithKeysEc E L] (s t c e m : E)
    (hs : ec_Causation (L := L) s) (ht : ec_Causation (L := L) t)
    (h1 : ec_includesCause (L := L) s c) (h2 : ec_includesCause (L := L) t c)
    (h3 : ec_includesEffect (L := L) s e) (h4 : ec_includesEffect (L := L) t e)
    (h5 : ec_satisfiesCausalModel (L := L) s m) (h6 : ec_satisfiesCausalModel (L := L) t m) : s = t :=
  EpistemicCausal.KeysEc.ec_Causation_key s t c e m hs ht h1 h2 h3 h4 h5 h6

end EpistemicCausal.Theorems
