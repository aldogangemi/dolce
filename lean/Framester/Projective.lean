/-
  Framester's projective semantics, stated set-theoretically and independently of the OWL schema.
  Hand-written. A frame is read as an n-ary relation, that is, a set of tuples indexed by its roles;
  a projection keeps the values of some roles. Core Lean only.
-/
namespace Framester.Projective

universe u v w

/-- A relation with argument places `ι` over the domain `D`. A frame is such a relation; its places
are its roles, plus one for the situation if the frame is read as in D&S. -/
abbrev Rel (ι : Type u) (D : Type v) := (ι → D) → Prop

variable {ι : Type u} {κ : Type u} {μ : Type u} {D : Type v}

/-- The projection of `R` on the places `f k`, for `k : κ`. -/
def proj (f : κ → ι) (R : Rel ι D) : Rel κ D :=
  fun s => ∃ t, R t ∧ ∀ k, s k = t (f k)

/-- The values that place `i` takes in `R`: its unary projection, as a class of entities. -/
def fillers (R : Rel ι D) (i : ι) (x : D) : Prop := ∃ t, R t ∧ t i = x

/-! ### Projections of projections are projections -/

theorem proj_proj (f : κ → ι) (g : μ → κ) (R : Rel ι D) : proj g (proj f R) = proj (fun m => f (g m)) R := by
  funext s; apply propext; constructor
  · rintro ⟨s', ⟨t, ht, h⟩, h'⟩
    exact ⟨t, ht, fun m => (h' m).trans (h (g m))⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨fun k => t (f k), ⟨t, ht, fun _ => rfl⟩, h⟩

theorem proj_self (R : Rel ι D) : proj (fun i => i) R = R := by
  funext s; apply propext; constructor
  · rintro ⟨t, ht, h⟩; rwa [show s = t from funext h]
  · exact fun h => ⟨s, h, fun _ => rfl⟩

/-- `P` is a projection of `R`: the parthood that role structure induces on frames. -/
def IsProjection (P : Rel κ D) (R : Rel ι D) : Prop := ∃ f : κ → ι, P = proj f R

theorem isProjection_refl (R : Rel ι D) : IsProjection R R := ⟨fun i => i, (proj_self R).symm⟩

theorem isProjection_trans {P : Rel μ D} {Q : Rel κ D} {R : Rel ι D}
    (h₁ : IsProjection P Q) (h₂ : IsProjection Q R) : IsProjection P R := by
  obtain ⟨g, rfl⟩ := h₁; obtain ⟨f, rfl⟩ := h₂
  exact ⟨fun m => f (g m), proj_proj f g R⟩

/-- The values of a place are the same whether read off a role or off the whole frame. -/
theorem fillers_proj (f : κ → ι) (R : Rel ι D) (k : κ) : fillers (proj f R) k = fillers R (f k) := by
  funext x; apply propext; constructor
  · rintro ⟨s, ⟨t, ht, h⟩, rfl⟩; exact ⟨t, ht, (h k).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨fun k => t (f k), ⟨t, ht, fun _ => rfl⟩, rfl⟩

/-! ### A frame is more than its roles

Two different ternary relations can have the same projection on every proper set of places. -/

def full : Rel (Fin 3) Bool := fun _ => True
def even : Rel (Fin 3) Bool := fun t => (t 0 ^^ t 1 ^^ t 2) = false

/-- They differ, but agree on every projection that leaves out a place `j`. -/
theorem frame_not_determined_by_projections :
    even ≠ full ∧ ∀ (κ : Type) (f : κ → Fin 3) (j : Fin 3), (∀ k, f k ≠ j) → proj f even = proj f full := by
  constructor
  · intro h
    have : even (fun i => decide (i = 0)) := h ▸ trivial
    exact absurd this (by unfold even; decide)
  · intro κ f j hj
    funext s; apply propext; constructor
    · rintro ⟨t, _, h⟩; exact ⟨t, trivial, h⟩
    · rintro ⟨t, _, h⟩
      -- flip the value at the unused place `j` when the parity is wrong
      refine ⟨fun i => if i = j then t i ^^ (t 0 ^^ t 1 ^^ t 2) else t i, ?_, fun k => by simp [hj k, h k]⟩
      unfold even
      match j with
      | 0 | 1 | 2 => cases h0 : t 0 <;> cases h1 : t 1 <;> cases h2 : t 2 <;> simp [h0, h1, h2]

/-! ### Selections

A selection is a type that constrains the values of a role. Several selections are alternatives. -/

/-- The types in `S` jointly select place `i` of `R`: every value has at least one of them. -/
def Selects (S : (D → Prop) → Prop) (R : Rel ι D) (i : ι) : Prop :=
  ∀ x, fillers R i x → ∃ T, S T ∧ T x

/-- Read as a union, adding a selection never excludes a value that was allowed. -/
theorem selects_mono {S S' : (D → Prop) → Prop} {R : Rel ι D} {i : ι} (h : ∀ T, S T → S' T)
    (hs : Selects S R i) : Selects S' R i :=
  fun x hx => let ⟨T, hT, hx⟩ := hs x hx; ⟨T, h T hT, hx⟩

/-- An entity in the unary projection of a role does play that role in some tuple of the frame. -/
theorem projection_plays {R : Rel ι D} {i : ι} {x : D} (h : fillers R i x) : ∃ t, R t ∧ t i = x := h

/-- An entity that only satisfies the selection need not: something may be sentient and never buy. -/
theorem selection_need_not_play :
    ∃ (R : Rel (Fin 2) Bool) (T : Bool → Prop) (x : Bool),
      Selects (fun T' => T' = T) R 0 ∧ T x ∧ ¬ fillers R 0 x :=
  ⟨fun t => t 0 = true, fun _ => True, false, fun _ _ => ⟨_, rfl, trivial⟩, trivial,
    fun ⟨_, ht, h⟩ => Bool.noConfusion (ht.symm.trans h)⟩

/-- A single selection is a projection of the frame's actual tuples exactly when each of its
instances plays the role. -/
theorem selection_eq_projection_iff {R : Rel ι D} {i : ι} {T : D → Prop}
    (h : Selects (fun T' => T' = T) R i) : fillers R i = T ↔ ∀ x, T x → fillers R i x := by
  constructor
  · intro e x hx; rw [e]; exact hx
  · intro h'; funext x; apply propext
    exact ⟨fun hx => let ⟨_, e, hT⟩ := h x hx; e ▸ hT, h' x⟩

/-- The admissible tuples of a frame: those that respect the type `T i` of every place `i`. -/
def admissible (T : ι → D → Prop) : Rel ι D := fun t => ∀ i, T i (t i)

/-- **The reading on which `unarySelection ⊑ unaryProjection` holds.** Each selection is the unary
projection of the frame of admissible (possible) tuples, provided the frame has some. -/
theorem selection_projection_of_admissible [DecidableEq ι] {T : ι → D → Prop} {t₀ : ι → D}
    (h₀ : admissible T t₀) (i : ι) : fillers (admissible T) i = T i := by
  funext x; apply propext; constructor
  · rintro ⟨t, ht, rfl⟩; exact ht i
  · intro hx
    refine ⟨fun j => if j = i then x else t₀ j, fun j => ?_, by simp⟩
    by_cases e : j = i
    · subst e; simpa using hx
    · simpa [e] using h₀ j

end Framester.Projective
