/-
  What the EpistemicCausal module does not entail, shown on the finite model `EpistemicCausal/Model.lean`. Hand-written.
  The named elements come from `models/scenario_epicausal.json`.
-/
import EpistemicCausal.Scenario

namespace EpistemicCausal.Independence
open DUL.Signature EpistemicCausal.SignatureEc EpistemicCausal.Scenario

local notation "Lit" => Unit

/-- **Truth is irrelevant to a stance.** Two sensings by one agent, of the same quality at the same time, assign different
regions, and both have a situation as content. The quality has only one of the regions, so one of the two situations is
false; it is a situation nonetheless, and its believer conceptualizes it. -/
theorem false_situation :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s t a q r r2 f g : E),
      ec_EpistemicSensing (L := Lit) s ∧
      ec_EpistemicSensing (L := Lit) t ∧
      ec_includesStanceHolder (L := Lit) s a ∧
      ec_includesStanceHolder (L := Lit) t a ∧
      ec_Belief (L := Lit) s ∧
      ec_Belief (L := Lit) t ∧
      ec_includesContent (L := Lit) s f ∧
      ec_includesContent (L := Lit) t g ∧
      DimensionalAttribution (L := Lit) f ∧
      DimensionalAttribution (L := Lit) g ∧
      includesAttribute (L := Lit) f r ∧
      includesAttribute (L := Lit) g r2 ∧
      ec_includesSensedQuality (L := Lit) s q ∧
      ec_includesSensedQuality (L := Lit) t q ∧
      ¬ hasRegion (L := Lit) q r ∧
      hasRegion (L := Lit) q r2 ∧
      conceptualizes (L := Lit) a f ∧
      ¬ SocialObject (L := Lit) f :=
  ⟨Model.E, Model.model, sensing1, sensing2, lab, cup_temperature, deg60, deg40, cup_is_at_60, cup_is_at_40,
    (by decide +kernel : Model.ec_EpistemicSensing sensing1),
    (by decide +kernel : Model.ec_EpistemicSensing sensing2),
    (by decide +kernel : Model.ec_includesStanceHolder sensing1 lab),
    (by decide +kernel : Model.ec_includesStanceHolder sensing2 lab),
    (by decide +kernel : Model.ec_Belief sensing1),
    (by decide +kernel : Model.ec_Belief sensing2),
    (by decide +kernel : Model.ec_includesContent sensing1 cup_is_at_60),
    (by decide +kernel : Model.ec_includesContent sensing2 cup_is_at_40),
    (by decide +kernel : Model.DimensionalAttribution cup_is_at_60),
    (by decide +kernel : Model.DimensionalAttribution cup_is_at_40),
    (by decide +kernel : Model.includesAttribute cup_is_at_60 deg60),
    (by decide +kernel : Model.includesAttribute cup_is_at_40 deg40),
    (by decide +kernel : Model.ec_includesSensedQuality sensing1 cup_temperature),
    (by decide +kernel : Model.ec_includesSensedQuality sensing2 cup_temperature),
    (by decide +kernel : ¬ Model.hasRegion cup_temperature deg60),
    (by decide +kernel : Model.hasRegion cup_temperature deg40),
    (by decide +kernel : Model.conceptualizes lab cup_is_at_60),
    (by decide +kernel : ¬ Model.SocialObject cup_is_at_60)⟩

/-- **Sensors provide data, agents interpret them.** Two agents take the same data of the same sensing event for different regions. The
sensor is not an agent, and has no stance. -/
theorem same_data_two_interpretations :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s t a b e m d r r2 : E),
      ec_includesStanceHolder (L := Lit) s a ∧
      ec_includesStanceHolder (L := Lit) t b ∧
      a ≠ b ∧
      ec_includesSensingEvent (L := Lit) s e ∧
      ec_includesSensingEvent (L := Lit) t e ∧
      ec_involvesSensor (L := Lit) e m ∧
      ec_yieldsData (L := Lit) e d ∧
      ec_includesSensorData (L := Lit) s d ∧
      ec_includesSensorData (L := Lit) t d ∧
      ec_includesSensedRegion (L := Lit) s r ∧
      ec_includesSensedRegion (L := Lit) t r2 ∧
      r ≠ r2 ∧
      ¬ Agent (L := Lit) m ∧
      ∀ x, ¬ ec_hasStanceTowards (L := Lit) m x :=
  ⟨Model.E, Model.model, sensing1, sensing3, lab, technician, reading1, thermometer1, voltage1, deg60, deg40,
    (by decide +kernel : Model.ec_includesStanceHolder sensing1 lab),
    (by decide +kernel : Model.ec_includesStanceHolder sensing3 technician),
    (by decide +kernel : lab ≠ technician),
    (by decide +kernel : Model.ec_includesSensingEvent sensing1 reading1),
    (by decide +kernel : Model.ec_includesSensingEvent sensing3 reading1),
    (by decide +kernel : Model.ec_involvesSensor reading1 thermometer1),
    (by decide +kernel : Model.ec_yieldsData reading1 voltage1),
    (by decide +kernel : Model.ec_includesSensorData sensing1 voltage1),
    (by decide +kernel : Model.ec_includesSensorData sensing3 voltage1),
    (by decide +kernel : Model.ec_includesSensedRegion sensing1 deg60),
    (by decide +kernel : Model.ec_includesSensedRegion sensing3 deg40),
    (by decide +kernel : deg60 ≠ deg40),
    (by decide +kernel : ¬ Model.Agent thermometer1),
    (by decide +kernel : ∀ x, ¬ Model.ec_hasStanceTowards thermometer1 x)⟩

/-- The same entity can be a sensor and an agent. -/
theorem sensor_and_agent :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (m : E),
      ec_Sensor (L := Lit) m ∧
      Agent (L := Lit) m :=
  ⟨Model.E, Model.model, smart_sensor,
    (by decide +kernel : Model.ec_Sensor smart_sensor),
    (by decide +kernel : Model.Agent smart_sensor)⟩

/-- **Belief and assumption.** Bob and a fact checker have opposite beliefs about one situation. Carol assumes the theory that this situation
satisfies, and has no stance towards the situation. -/
theorem assuming_is_not_believing :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s t u a b c p d m n : E),
      ec_includesStanceHolder (L := Lit) s a ∧
      ec_includesStanceHolder (L := Lit) t b ∧
      a ≠ b ∧
      ec_includesContent (L := Lit) s p ∧
      ec_includesContent (L := Lit) t p ∧
      ec_includesEpistemicMode (L := Lit) s m ∧
      ec_includesEpistemicMode (L := Lit) t n ∧
      m ≠ n ∧
      ec_Belief (L := Lit) s ∧
      ec_Belief (L := Lit) t ∧
      ec_includesStanceHolder (L := Lit) u c ∧
      ec_includesContent (L := Lit) u d ∧
      satisfies (L := Lit) p d ∧
      ec_Assumption (L := Lit) u ∧
      ¬ ec_Belief (L := Lit) u ∧
      ¬ ec_hasStanceTowards (L := Lit) c p ∧
      ¬ ec_believes (L := Lit) b p :=
  ⟨Model.E, Model.model, bob_on_plot, checker_on_plot, carol_on_theory, bob, checker, carol, plot, plot_theory, believing, denying,
    (by decide +kernel : Model.ec_includesStanceHolder bob_on_plot bob),
    (by decide +kernel : Model.ec_includesStanceHolder checker_on_plot checker),
    (by decide +kernel : bob ≠ checker),
    (by decide +kernel : Model.ec_includesContent bob_on_plot plot),
    (by decide +kernel : Model.ec_includesContent checker_on_plot plot),
    (by decide +kernel : Model.ec_includesEpistemicMode bob_on_plot believing),
    (by decide +kernel : Model.ec_includesEpistemicMode checker_on_plot denying),
    (by decide +kernel : believing ≠ denying),
    (by decide +kernel : Model.ec_Belief bob_on_plot),
    (by decide +kernel : Model.ec_Belief checker_on_plot),
    (by decide +kernel : Model.ec_includesStanceHolder carol_on_theory carol),
    (by decide +kernel : Model.ec_includesContent carol_on_theory plot_theory),
    (by decide +kernel : Model.satisfies plot plot_theory),
    (by decide +kernel : Model.ec_Assumption carol_on_theory),
    (by decide +kernel : ¬ Model.ec_Belief carol_on_theory),
    (by decide +kernel : ¬ Model.ec_hasStanceTowards carol plot),
    (by decide +kernel : ¬ Model.ec_believes checker plot)⟩

/-- A causation can be counterfactual, as it need not be the case. -/
theorem counterfactual_causation :
    ∃ (E : Type) (_ : TheoryWithKeysEc E Lit) (s b : E),
      ec_Causation (L := Lit) s ∧
      ec_CounterfactualSituation (L := Lit) s ∧
      ec_Causation (L := Lit) b ∧
      ¬ ec_CounterfactualSituation (L := Lit) b :=
  ⟨Model.E, Model.model, would_have_happened, brick_breaks_window,
    (by decide +kernel : Model.ec_Causation would_have_happened),
    (by decide +kernel : Model.ec_CounterfactualSituation would_have_happened),
    (by decide +kernel : Model.ec_Causation brick_breaks_window),
    (by decide +kernel : ¬ Model.ec_CounterfactualSituation brick_breaks_window)⟩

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
