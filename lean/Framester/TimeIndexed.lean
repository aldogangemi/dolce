/-
  `playsRoleIn` as a reduction of DUL's time-indexed `Classification`. Hand-written.

  `playsRoleIn e f` says that, at some time, `e` played a role of the frame `f`. DUL reifies "e is
  classified by r at t" as a `Classification` with `includesEntity`, `includesConcept` and `includesTime`,
  and `isClassifiedBy` follows from it by the chain `isEntityIncludedIn ∘ includesConcept`.
-/
import Framester.Core.Axioms

namespace Framester.TimeIndexed

open DUL.Signature Framester.Core.SignatureFs

universe u
variable {E : Type u} [T : Framester.Core.TheoryFs E]
local notation "Lit" => Framester.Literal

/-- `playsRoleIn` reduces the time-indexed relation: whoever is included in a `Classification` together
with a role of the frame `f` plays a role in `f`. -/
theorem playsRoleIn_of_classification {c e r f : E} (he : includesEntity (L := Lit) c e)
    (hr : includesConcept (L := Lit) c r) (hf : fs_semanticRoleOf r f) : fs_playsRoleIn e f :=
  T.fs_playsRoleIn_chain1 e r f
    (T.isClassifiedBy_chain1 e c r ((T.includesEntity_inv_isEntityIncludedIn c e).1 he) hr) hf

/-- Situation `c` says that `e` is classified by `r` at `t`. -/
structure ClassifiedAt (c e r t : E) : Prop where
  entity : includesEntity (L := Lit) c e
  concept : includesConcept (L := Lit) c r
  time : includesTime (L := Lit) c t

/-- Every `Classification` says of some entity, concept and time that one classifies the other then. -/
theorem classification_classifies {c : E} (h : Classification (L := Lit) c) :
    ∃ e r t, ClassifiedAt c e r t ∧ Concept (L := Lit) r ∧ TimeInterval (L := Lit) t ∧
      isClassifiedBy (L := Lit) e r := by
  obtain ⟨e, he, _⟩ := T.Classification_sub_some_includesEntity_Entity c h
  obtain ⟨r, hr, hc⟩ := T.Classification_sub_some_includesConcept_Concept c h
  obtain ⟨t, ht, hi⟩ := T.Classification_sub_some_includesTime_TimeInterval c h
  exact ⟨e, r, t, ⟨he, hr, ht⟩, hc, hi,
    T.isClassifiedBy_chain1 e c r ((T.includesEntity_inv_isEntityIncludedIn c e).1 he) hr⟩

/-- `e` plays a role of the frame `f` at `t`. -/
def PlaysRoleAt (e f t : E) : Prop :=
  ∃ c r, ClassifiedAt c e r t ∧ fs_semanticRoleOf r f

/-- Playing a role at a time implies `playsRoleIn`. -/
theorem playsRoleIn_of_at {e f t : E} (h : PlaysRoleAt e f t) : fs_playsRoleIn e f := by
  obtain ⟨_, _, h, hr⟩ := h
  exact playsRoleIn_of_classification h.entity h.concept hr

/-- All the entities included in a `Classification` are classified by all its concepts, so each one should
include a single entity and a single concept. -/
theorem classification_crosses {c e₁ e₂ r₁ r₂ : E} (h₁ : includesEntity (L := Lit) c e₁)
    (h₂ : includesEntity (L := Lit) c e₂) (k₁ : includesConcept (L := Lit) c r₁)
    (k₂ : includesConcept (L := Lit) c r₂) :
    isClassifiedBy (L := Lit) e₁ r₂ ∧ isClassifiedBy (L := Lit) e₂ r₁ :=
  ⟨T.isClassifiedBy_chain1 e₁ c r₂ ((T.includesEntity_inv_isEntityIncludedIn c e₁).1 h₁) k₂,
   T.isClassifiedBy_chain1 e₂ c r₁ ((T.includesEntity_inv_isEntityIncludedIn c e₂).1 h₂) k₁⟩

/-- **Why `isSettingFor` is not enough.** If being in the setting of a `Classification` together with a
concept meant being classified by it, then in every `Classification` the concept would classify itself,
and also the time interval. -/
theorem naive_reduction_overgenerates
    (naive : ∀ c e r : E, Classification (L := Lit) c → isSettingFor (L := Lit) c e → isSettingFor (L := Lit) c r →
      Concept (L := Lit) r → isClassifiedBy (L := Lit) e r)
    {c : E} (h : Classification (L := Lit) c) :
    ∃ r t : E, Concept (L := Lit) r ∧ isClassifiedBy (L := Lit) r r ∧
      TimeInterval (L := Lit) t ∧ isClassifiedBy (L := Lit) t r := by
  obtain ⟨r, hr, hc⟩ := T.Classification_sub_some_includesConcept_Concept c h
  obtain ⟨t, ht, hi⟩ := T.Classification_sub_some_includesTime_TimeInterval c h
  have hr := T.includesConcept_sub_isSettingFor c r hr
  have ht := T.includesTime_sub_isSettingFor c t ht
  exact ⟨r, t, hc, naive c r r h hr hr hc, hi, naive c t r h ht hr hc⟩

end Framester.TimeIndexed
