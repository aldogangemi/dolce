/-
  What the EpistemicCausal module does not entail, shown on the finite model `EpistemicCausal/Model.lean`. Hand-written.
  The named elements come from `models/scenario_epicausal.json`.
-/
import EpistemicCausal.Scenario

namespace EpistemicCausal.Independence
open DUL.Signature EpistemicCausal.SignatureEc EpistemicCausal.Scenario

local notation "Lit" => Unit

/-- **Sensing is not factive.** Two sensings by one agent, of the same quality at the same time, report different
regions. The quality has only one of them, and only the correct sensing is ascertained. -/
theorem sensors_can_disagree :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s t q r r' a n : E),
      ec_EpistemicSensing (L := Lit) s ∧ ec_EpistemicSensing (L := Lit) t ∧
      ec_includesStanceHolder (L := Lit) s a ∧ ec_includesStanceHolder (L := Lit) t a ∧
      includesTime (L := Lit) s n ∧ includesTime (L := Lit) t n ∧
      ec_includesSensedQuality (L := Lit) s q ∧ ec_includesSensedQuality (L := Lit) t q ∧
      ec_includesSensedRegion (L := Lit) s r ∧ ec_includesSensedRegion (L := Lit) t r' ∧ r ≠ r' ∧
      ¬ hasRegion (L := Lit) q r ∧ hasRegion (L := Lit) q r' ∧
      ¬ ec_AscertainedStance (L := Lit) s ∧ ec_AscertainedStance (L := Lit) t :=
  ⟨Model.E, Model.model, sensing1, sensing2, cup_temperature, deg60, deg40, lab, noon,
    (by decide +kernel : Model.ec_EpistemicSensing sensing1), (by decide +kernel : Model.ec_EpistemicSensing sensing2),
    (by decide +kernel : Model.ec_includesStanceHolder sensing1 lab), (by decide +kernel : Model.ec_includesStanceHolder sensing2 lab),
    (by decide +kernel : Model.includesTime sensing1 noon), (by decide +kernel : Model.includesTime sensing2 noon),
    (by decide +kernel : Model.ec_includesSensedQuality sensing1 cup_temperature),
    (by decide +kernel : Model.ec_includesSensedQuality sensing2 cup_temperature),
    (by decide +kernel : Model.ec_includesSensedRegion sensing1 deg60), (by decide +kernel : Model.ec_includesSensedRegion sensing2 deg40),
    (by decide +kernel : deg60 ≠ deg40), (by decide +kernel : ¬ Model.hasRegion cup_temperature deg60),
    (by decide +kernel : Model.hasRegion cup_temperature deg40), (by decide +kernel : ¬ Model.ec_AscertainedStance sensing1),
    (by decide +kernel : Model.ec_AscertainedStance sensing2)⟩

/-- A stance need not be an attribution or a classification. -/
theorem stance_not_attribution :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s : E),
      ec_EpistemicSensing (L := Lit) s ∧ ¬ Attribution (L := Lit) s ∧ ¬ Classification (L := Lit) s :=
  ⟨Model.E, Model.model, sensing1, (by decide +kernel : Model.ec_EpistemicSensing sensing1),
    (by decide +kernel : ¬ Model.Attribution sensing1), (by decide +kernel : ¬ Model.Classification sensing1)⟩

/-- **The broken window.** The brick causes the breaking; the canary's singing causes nothing. -/
theorem brick_not_canary :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (b s w : E),
      Event (L := Lit) s ∧ ec_causes (L := Lit) b w ∧ ∀ x, ¬ ec_isCausallyUpstreamOf (L := Lit) s x :=
  ⟨Model.E, Model.model, brick_flies, canary_sings, window_breaks, (by decide +kernel : Model.Event canary_sings),
    (by decide +kernel : Model.ec_causes brick_flies window_breaks),
    (by decide +kernel : ∀ x, ¬ Model.ec_isCausallyUpstreamOf canary_sings x)⟩

/-- `causes` is not transitive, although the brick is upstream of the falling glass. -/
theorem causes_not_transitive :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (x y z : E),
      ec_causes (L := Lit) x y ∧ ec_causes (L := Lit) y z ∧ ec_isCausallyUpstreamOf (L := Lit) x z ∧ ¬ ec_causes (L := Lit) x z :=
  ⟨Model.E, Model.model, brick_flies, window_breaks, glass_falls,
    (by decide +kernel : Model.ec_causes brick_flies window_breaks), (by decide +kernel : Model.ec_causes window_breaks glass_falls),
    (by decide +kernel : Model.ec_isCausallyUpstreamOf brick_flies glass_falls),
    (by decide +kernel : ¬ Model.ec_causes brick_flies glass_falls)⟩

/-- Enabling is not causing, not even at a distance. -/
theorem enabling_not_upstream :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s a b : E),
      ec_includesEnabler (L := Lit) s a ∧ ec_includesEnabled (L := Lit) s b ∧ ¬ ec_isCausallyUpstreamOf (L := Lit) a b :=
  ⟨Model.E, Model.model, sale_enables_shooting, sale, shooting,
    (by decide +kernel : Model.ec_includesEnabler sale_enables_shooting sale),
    (by decide +kernel : Model.ec_includesEnabled sale_enables_shooting shooting),
    (by decide +kernel : ¬ Model.ec_isCausallyUpstreamOf sale shooting)⟩

/-- **A law without cases.** A causality can hold between two types that classify nothing, and it is not time-indexed. -/
theorem causality_without_causation :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (k x y : E),
      ec_Causality (L := Lit) k ∧ ec_includesCauseType (L := Lit) k x ∧ ec_includesEffectType (L := Lit) k y ∧
      (∀ z, ¬ classifies (L := Lit) x z) ∧ (∀ z, ¬ classifies (L := Lit) y z) ∧
      (∀ s, ¬ ec_instantiatesCausality (L := Lit) s k) ∧ ¬ TimeIndexedRelation (L := Lit) k :=
  ⟨Model.E, Model.model, unrealized, eclipse, panic, (by decide +kernel : Model.ec_Causality unrealized),
    (by decide +kernel : Model.ec_includesCauseType unrealized eclipse), (by decide +kernel : Model.ec_includesEffectType unrealized panic),
    (by decide +kernel : ∀ z, ¬ Model.classifies eclipse z), (by decide +kernel : ∀ z, ¬ Model.classifies panic z),
    (by decide +kernel : ∀ s, ¬ Model.ec_instantiatesCausality s unrealized), (by decide +kernel : ¬ Model.TimeIndexedRelation unrealized)⟩

end EpistemicCausal.Independence
