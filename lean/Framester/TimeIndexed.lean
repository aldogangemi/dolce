/-
  `playsRoleIn` as a reduction of DUL's time-indexed `Classification`. Hand-written.

  `playsRoleIn e f` is meant to say that, at some time, `e` played a role of the frame `f`. DUL 4.6
  reifies "e is classified by r at t" as a situation of type `Classification`, but its axioms only say
  that such a situation `isSettingFor` some entity, some concept and some time interval.
-/
import Framester.Core.Axioms

namespace Framester.TimeIndexed

open DUL.Signature Framester.Core.SignatureFs

universe u
variable {E : Type u} [T : Framester.Core.TheoryFs E]
local notation "Lit" => Framester.Literal

/-- **Reading the places off `isSettingFor` does not work.** If being in the setting of a
`Classification` together with a concept meant being classified by it, then in every `Classification`
the concept would classify itself, and also the time interval. -/
theorem naive_reduction_overgenerates
    (naive : ∀ c e r : E, Classification (L := Lit) c → isSettingFor (L := Lit) c e → isSettingFor (L := Lit) c r →
      Concept (L := Lit) r → isClassifiedBy (L := Lit) e r)
    {c : E} (h : Classification (L := Lit) c) :
    ∃ r t : E, Concept (L := Lit) r ∧ isClassifiedBy (L := Lit) r r ∧
      TimeInterval (L := Lit) t ∧ isClassifiedBy (L := Lit) t r := by
  obtain ⟨r, hr, hc⟩ := T.Classification_sub_some_isSettingFor_Concept c h
  obtain ⟨t, ht, hi⟩ := T.Classification_sub_some_isSettingFor_TimeInterval c h
  exact ⟨r, t, hc, naive c r r h hr hr hc, hi, naive c t r h ht hr hc⟩

/-! ### The reduction, given a property for the classifying concept

`includesConcept` stands for a property that DUL does not have. It would do for `Classification` what
`includesAttribute` does for `Attribution`. -/

variable (includesConcept : E → E → Prop)

/-- Situation `c` says that `e` is classified by `r` at `t`. -/
structure ClassifiedAt (c e r t : E) : Prop where
  classification : Classification (L := Lit) c
  entity : includesEntity (L := Lit) c e
  concept : includesConcept c r
  time : includesTime (L := Lit) c t

/-- `e` plays a role of the frame `f` at `t`. -/
def PlaysRoleAt (e f t : E) : Prop :=
  ∃ c r, ClassifiedAt includesConcept c e r t ∧ fs_semanticRoleOf r f

/-- With the chain `isEntityIncludedIn ∘ includesConcept ⊑ isClassifiedBy`, playing a role at a time
implies `playsRoleIn`: the binary relation is the reduction of the time-indexed one. -/
theorem playsRoleIn_of_at
    (chain : ∀ e c r : E, isEntityIncludedIn (L := Lit) e c → includesConcept c r → isClassifiedBy (L := Lit) e r)
    {e f t : E} (h : PlaysRoleAt includesConcept e f t) : fs_playsRoleIn e f := by
  obtain ⟨c, r, h, hr⟩ := h
  exact T.fs_playsRoleIn_chain1 e r f
    (chain e c r ((T.includesEntity_inv_isEntityIncludedIn c e).1 h.entity) h.concept) hr

end Framester.TimeIndexed
