/-
  What the EpistemicCausal module entails, in every model (over DUL 4.7). Hand-written.
-/
import EpistemicCausal.Axioms

namespace EpistemicCausal.Theorems
universe u v
variable {E : Type u} {L : Type v} [EpistemicCausal.TheoryEc E L]
open DUL.Signature DUL.PropertyHierarchy DUL.Inverses DUL.Chains
open EpistemicCausal.SignatureEc EpistemicCausal.TaxonomyEc EpistemicCausal.DefinitionsEc EpistemicCausal.DisjointnessEc
open EpistemicCausal.DomainRangeEc EpistemicCausal.PropertyHierarchyEc EpistemicCausal.ChainsEc

/-- An ascertained stance has in its scope a situation that satisfies its content: the fact that it is about. -/
theorem ascertained_has_fact (s : E) (h : ec_AscertainedStance (L := L) s) :
    ∃ d f : E, ec_includesContent (L := L) s d ∧ isSatisfiedBy (L := L) d f ∧ hasInScope (L := L) s f := by
  obtain ⟨_, _, d, hd, f, hf, _⟩ := (ec_AscertainedStance_def s).1 h
  exact ⟨d, f, hd, hf, hasInScope_chain1 s d f (ec_includesContent_sub_isSettingFor s d hd) hf⟩

/-- Every sensing gives some agent a stance towards some description, which that agent conceptualizes. -/
theorem sensing_gives_stance (s : E) (h : ec_EpistemicSensing (L := L) s) :
    ∃ a d : E, Agent (L := L) a ∧ ec_hasStanceTowards (L := L) a d ∧ conceptualizes (L := L) a d := by
  have hs := ec_EpistemicSensing_sub_ec_EpistemicStance s h
  obtain ⟨a, ha, hA⟩ := ec_EpistemicStance_sub_some_ec_includesStanceHolder_Agent s hs
  obtain ⟨d, hd, _⟩ := ec_EpistemicStance_sub_some_ec_includesContent_Description s hs
  have := ec_hasStanceTowards_chain1 a s d ha hd
  exact ⟨a, d, hA, this, ec_hasStanceTowards_sub_conceptualizes a d this⟩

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

/-- What satisfies a counterfactual claim is either a causation or a counterfactual situation, never both. -/
theorem counterfactual_claim_cases (c a : E) (hc : ec_CounterfactualClaim (L := L) c) (h : isSatisfiedBy (L := L) c a) :
    (ec_Causation (L := L) a ∧ ¬ ec_CounterfactualSituation (L := L) a) ∨
    (ec_CounterfactualSituation (L := L) a ∧ ¬ ec_Causation (L := L) a) :=
  (ec_CounterfactualClaim_sub_only_isSatisfiedBy_ec_Causation_or_ec_CounterfactualSituation c hc a h).elim
    (fun p => .inl ⟨p, ec_Causation_disj_ec_CounterfactualSituation a p⟩)
    (fun q => .inr ⟨q, fun p => ec_Causation_disj_ec_CounterfactualSituation a p q⟩)

/-- **Relativity.** Two causations with the same cause and effect are the same if they share a causal model
(first-order reading of the key). -/
theorem same_causation {E : Type u} {L : Type v} [EpistemicCausal.TheoryWithKeysEc E L] (s t c e m : E)
    (hs : ec_Causation (L := L) s) (ht : ec_Causation (L := L) t)
    (h1 : ec_includesCause (L := L) s c) (h2 : ec_includesCause (L := L) t c)
    (h3 : ec_includesEffect (L := L) s e) (h4 : ec_includesEffect (L := L) t e)
    (h5 : ec_satisfiesCausalModel (L := L) s m) (h6 : ec_satisfiesCausalModel (L := L) t m) : s = t :=
  EpistemicCausal.KeysEc.ec_Causation_key s t c e m hs ht h1 h2 h3 h4 h5 h6

end EpistemicCausal.Theorems
