/-
  Hohfeld's correlatives and opposites. Hand-written; Lean-only. normativepositions.owl 8.2 has the
  correlatives on tasks (`System.has_right_duty` and the others) as axioms.

  Part 1 states the positions as relations between a holder, a counterparty and a task, which is how the
  comments of normativepositions.owl explain them. Part 2 relates them to the binary (role, task)
  properties of the ontology, which forget the counterparty.
-/
namespace CLO.Hohfeld
universe u v

/-- Legal relations between parties `A` about tasks `T`. `neg t` is refraining from `t`.
Duties are taken as consistent: nobody owes the same party both `t` and refraining from `t`. -/
structure System (A : Type u) (T : Type v) where
  duty : A → A → T → Prop
  power : A → A → T → Prop
  neg : T → T
  neg_neg : ∀ t, neg (neg t) = t
  consistent : ∀ x y t, duty x y t → ¬ duty x y (neg t)

namespace System
variable {A : Type u} {T : Type v} (S : System A T)

/-- `x` can claim `t` from `y`. -/
def right (x y : A) (t : T) : Prop := S.duty y x t
/-- `x` is free towards `y` to do `t`: no duty to refrain. -/
def privilege (x y : A) (t : T) : Prop := ¬ S.duty x y (S.neg t)
/-- `x` has no claim that `y` refrain from `t`. -/
def nonRight (x y : A) (t : T) : Prop := ¬ S.right x y (S.neg t)
def liability (x y : A) (t : T) : Prop := S.power y x t
def disability (x y : A) (t : T) : Prop := ¬ S.power x y t
def immunity (x y : A) (t : T) : Prop := ¬ S.liability x y t

/-! ### Correlatives: same task, parties swapped -/
theorem right_duty (x y : A) (t : T) : S.right x y t ↔ S.duty y x t := Iff.rfl
theorem privilege_nonRight (x y : A) (t : T) : S.privilege x y t ↔ S.nonRight y x t := Iff.rfl
theorem power_liability (x y : A) (t : T) : S.power x y t ↔ S.liability y x t := Iff.rfl
theorem immunity_disability (x y : A) (t : T) : S.immunity x y t ↔ S.disability y x t := Iff.rfl

/-! ### Opposites: same parties. For duty and right the task is negated; for power it is not. -/
theorem duty_opposite (x y : A) (t : T) : S.privilege x y t ↔ ¬ S.duty x y (S.neg t) := Iff.rfl
theorem right_opposite (x y : A) (t : T) : S.nonRight x y t ↔ ¬ S.right x y (S.neg t) := Iff.rfl
theorem power_opposite (x y : A) (t : T) : S.disability x y t ↔ ¬ S.power x y t := Iff.rfl
theorem liability_opposite (x y : A) (t : T) : S.immunity x y t ↔ ¬ S.liability x y t := Iff.rfl

/-- What one must do one may do: duty and privilege go together on the same task. -/
theorem duty_privilege (x y : A) (t : T) (h : S.duty x y t) : S.privilege x y t := S.consistent x y t h

/-- So duty and privilege must not be opposed on the same task: that would rule out every duty. -/
theorem same_task_opposites_absurd (h : ∀ x y t, S.duty x y t → ¬ S.privilege x y t) : ∀ x y t, ¬ S.duty x y t :=
  fun x y t d => h x y t d (S.duty_privilege x y t d)

/-! ### The binary properties of normativepositions.owl: the counterparty is projected away -/
def has (R : A → A → T → Prop) (x : A) (t : T) : Prop := ∃ y, R x y t

/-- Correlativity survives, on the task: someone has a right to `t` iff someone has a duty to `t`. -/
theorem has_right_duty (t : T) : (∃ x, has S.right x t) ↔ ∃ y, has S.duty y t :=
  ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩⟩
theorem has_privilege_nonRight (t : T) : (∃ x, has S.privilege x t) ↔ ∃ y, has S.nonRight y t :=
  ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩⟩
theorem has_power_liability (t : T) : (∃ x, has S.power x t) ↔ ∃ y, has S.liability y t :=
  ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩⟩
theorem has_immunity_disability (t : T) : (∃ x, has S.immunity x t) ↔ ∃ y, has S.disability y t :=
  ⟨fun ⟨x, y, h⟩ => ⟨y, x, h⟩, fun ⟨y, x, h⟩ => ⟨x, y, h⟩⟩

end System

/-- Opposition does not survive: a party can have a power towards one counterparty and a disability towards
another, on the same task. Declaring the binary properties disjoint would be wrong. -/
theorem has_power_and_disability :
    ∃ (S : System Bool Bool) (x : Bool) (t : Bool), System.has S.power x t ∧ System.has S.disability x t :=
  ⟨{ duty := fun _ _ _ => False, power := fun _ y _ => y = true, neg := not, neg_neg := by decide,
     consistent := fun _ _ _ h => h.elim }, true, true, ⟨true, rfl⟩, ⟨false, by simp [System.disability]⟩⟩

end CLO.Hohfeld
