/-
  Extra model-checking lemmas for the DOLCE branches and the bridge, on top of `DUL.Kit`:
  functional and inverse-functional properties, and qualified or unqualified "at most k"
  restrictions, each reduced to a check that counts the set bits of a row.
  Hand-written. Uses only Lean's core library; no `Classical.choice`.
-/
import DUL.Kit

namespace DOLCE.Kit
open DUL.Kit

/-- `rng n = [n-1, ..., 1, 0]`. (Core's `List.range` lemmas go through `Classical.choice`; these
small facts are proved here without it.) -/
def rng : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rng k

theorem mem_rng : ∀ {n i : Nat}, i ∈ rng n ↔ i < n
  | 0, i => ⟨fun h => (nomatch h), fun h => absurd h (Nat.not_lt_zero i)⟩
  | k + 1, i => by
    constructor
    · intro h
      cases h with
      | head => exact Nat.lt_succ_self k
      | tail _ h => exact Nat.lt_succ_of_lt (mem_rng.1 h)
    · intro h
      by_cases hk : i = k
      · rw [hk]; exact List.Mem.head _
      · exact List.Mem.tail _ (mem_rng.2 (by omega))

theorem rng_nodup : ∀ n : Nat, (rng n).Nodup
  | 0 => List.nodup_nil
  | k + 1 => List.nodup_cons.2 ⟨fun h => Nat.lt_irrefl k (mem_rng.1 h), rng_nodup k⟩

/-- `l` without the occurrences of `a`. -/
def rmv (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: t => if b = a then rmv a t else b :: rmv a t

theorem mem_rmv {a x : Nat} (hx : x ≠ a) : ∀ {l : List Nat}, x ∈ l → x ∈ rmv a l
  | b :: t, h => by
    by_cases hb : b = a
    · rw [rmv, if_pos hb]
      cases h with
      | head => exact absurd hb hx
      | tail _ h => exact mem_rmv hx h
    · rw [rmv, if_neg hb]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (mem_rmv hx h)

theorem length_rmv_le (a : Nat) : ∀ l : List Nat, (rmv a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: t => by
    by_cases hb : b = a
    · rw [rmv, if_pos hb, List.length_cons]; exact Nat.le_succ_of_le (length_rmv_le a t)
    · rw [rmv, if_neg hb, List.length_cons, List.length_cons]; exact Nat.succ_le_succ (length_rmv_le a t)

theorem length_rmv_lt {a : Nat} : ∀ {l : List Nat}, a ∈ l → (rmv a l).length < l.length
  | b :: t, h => by
    by_cases hb : b = a
    · rw [rmv, if_pos hb, List.length_cons]; exact Nat.lt_succ_of_le (length_rmv_le a t)
    · rw [rmv, if_neg hb, List.length_cons, List.length_cons]
      cases h with
      | head => exact absurd rfl hb
      | tail _ h => exact Nat.succ_lt_succ (length_rmv_lt h)

/-- The positions below `n` of the set bits of `m`, as a list without duplicates. -/
def bits (n m : Nat) : List Nat := (rng n).filter (fun i => m.testBit i)

theorem mem_bits {n m i : Nat} (hi : i < n) (h : m.testBit i = true) : i ∈ bits n m :=
  List.mem_filter.2 ⟨mem_rng.2 hi, h⟩

/-- A duplicate-free list contained in another is no longer than it (pigeonhole), for lists of
naturals. Same proof as core's `List.Nodup.length_le_of_subset`, but with `Nat`'s decidable
equality instead of `classical`. -/
theorem nodup_length_le : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, h₁, hsub => by
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    have htsub : ∀ x ∈ t, x ∈ rmv a l₂ := by
      intro x hx
      have hxa : x ≠ a := fun h => h₁.1 (h ▸ hx)
      exact mem_rmv hxa (hsub x (List.Mem.tail _ hx))
    have hih := nodup_length_le h₁.2 htsub
    have hlt := length_rmv_lt ha
    rw [List.length_cons]
    omega

theorem nodup_map_val {n : Nat} : ∀ {ys : List (Fin n)}, ys.Nodup → (ys.map Fin.val).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_val h.2⟩
    intro hm
    obtain ⟨z, hz, hzv⟩ := List.mem_map.1 hm
    exact h.1 (Fin.ext hzv ▸ hz)

section Templates
variable {n : Nat}

/-- Qualified "at most k": for every `x` in `A`, the `R`-successors of `x` in `D` are at most `k`,
stated for every duplicate-free list of such successors. -/
theorem maxq {A R D k : Nat}
    (h : allLT n (fun x => !A.testBit x || decide ((bits n (row n R x &&& D)).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, R.testBit (x.val * n + y.val) = true ∧ D.testBit y.val = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (row n R x.val &&& D) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2⟩ := hys y hy
    exact mem_bits y.isLt (by rw [Nat.testBit_and, row_testBit y.isLt, h1, h2]; rfl)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

/-- Unqualified "at most k". -/
theorem maxu {A R k : Nat}
    (h : allLT n (fun x => !A.testBit x || decide ((bits n (row n R x)).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, R.testBit (x.val * n + y.val) = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (row n R x.val) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact mem_bits y.isLt (by rw [row_testBit y.isLt]; exact hys y hy)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

theorem eq_of_mem_of_length_le_one : ∀ {l : List Nat} {a b : Nat}, l.length ≤ 1 → a ∈ l → b ∈ l → a = b
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | [c], _, _, _, ha, hb => by
    rw [List.mem_singleton] at ha hb; rw [ha, hb]
  | _ :: _ :: _, _, _, hl, _, _ => by simp at hl

/-- Functional property: every row has at most one set bit. -/
theorem func {R : Nat}
    (h : allLT n (fun x => decide ((bits n (row n R x)).length ≤ 1)) = true) :
    ∀ x y z : Fin n, R.testBit (x.val * n + y.val) = true → R.testBit (x.val * n + z.val) = true → y = z := by
  intro x y z hy hz
  have hc := allLT_spec h x.val x.isLt
  simp only [decide_eq_true_eq] at hc
  exact Fin.ext (eq_of_mem_of_length_le_one hc
    (mem_bits y.isLt (by rw [row_testBit y.isLt]; exact hy))
    (mem_bits z.isLt (by rw [row_testBit z.isLt]; exact hz)))

end Templates

/-! From the list form of "at most k" to the first-order form used in the theories:
among any `k + 1` elements with the property, two are equal. -/

theorem fol1 {α : Type} [DecidableEq α] {P : α → Prop}
    (f : ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ 1) :
    ∀ y0 y1, P y0 → P y1 → y0 = y1 := by
  intro y0 y1 h0 h1
  apply Decidable.byContradiction
  intro hne
  have := f [y0, y1] (by simp [List.nodup_cons, hne]) (by simp [h0, h1])
  simp at this

theorem fol2 {α : Type} [DecidableEq α] {P : α → Prop}
    (f : ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ 2) :
    ∀ y0 y1 y2, P y0 → P y1 → P y2 → (y0 = y1 ∨ y0 = y2 ∨ y1 = y2) := by
  intro y0 y1 y2 h0 h1 h2
  apply Decidable.byContradiction
  intro hne
  simp only [not_or] at hne
  obtain ⟨e01, e02, e12⟩ := hne
  have := f [y0, y1, y2] (by simp [List.nodup_cons, e01, e02, e12]) (by simp [h0, h1, h2])
  simp at this

theorem fol3 {α : Type} [DecidableEq α] {P : α → Prop}
    (f : ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ 3) :
    ∀ y0 y1 y2 y3, P y0 → P y1 → P y2 → P y3 →
      (y0 = y1 ∨ y0 = y2 ∨ y0 = y3 ∨ y1 = y2 ∨ y1 = y3 ∨ y2 = y3) := by
  intro y0 y1 y2 y3 h0 h1 h2 h3
  apply Decidable.byContradiction
  intro hne
  simp only [not_or] at hne
  obtain ⟨e01, e02, e03, e12, e13, e23⟩ := hne
  have := f [y0, y1, y2, y3] (by simp [List.nodup_cons, e01, e02, e03, e12, e13, e23])
    (by simp [h0, h1, h2, h3])
  simp at this

theorem fol4 {α : Type} [DecidableEq α] {P : α → Prop}
    (f : ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ 4) :
    ∀ y0 y1 y2 y3 y4, P y0 → P y1 → P y2 → P y3 → P y4 →
      (y0 = y1 ∨ y0 = y2 ∨ y0 = y3 ∨ y0 = y4 ∨ y1 = y2 ∨ y1 = y3 ∨ y1 = y4 ∨ y2 = y3 ∨ y2 = y4 ∨
        y3 = y4) := by
  intro y0 y1 y2 y3 y4 h0 h1 h2 h3 h4
  apply Decidable.byContradiction
  intro hne
  simp only [not_or] at hne
  obtain ⟨e01, e02, e03, e04, e12, e13, e14, e23, e24, e34⟩ := hne
  have := f [y0, y1, y2, y3, y4]
    (by simp [List.nodup_cons, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34])
    (by simp [h0, h1, h2, h3, h4])
  simp at this

/-! ## Row form

The models of the DOLCE branches and of the bridge interpret a property `p` as
`(row n R x).testBit y`, so that the kernel extracts each row of a big matrix once (its whnf
cache keeps it) instead of shifting the whole matrix for every pair. The templates below are
stated in that form. -/

section Rows
variable {n : Nat}

theorem testBit_lt_of_row {R x i : Nat} (h : (row n R x).testBit i = true) : i < n := by
  simp only [row, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem domainR {R D : Nat}
    (h : allLT n (fun x => (row n R x == 0) || D.testBit x) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true → D.testBit x.val = true := by
  intro x y hr
  have hx := allLT_spec h x.val x.isLt
  have hz : (row n R x.val == 0) = false := ne_zero_of_testBit hr
  simpa [hz] using hx

theorem rangeR {R D : Nat}
    (h : allLT n (fun x => (row n R x ||| D == D)) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true → D.testBit y.val = true :=
  fun x _ hr => testBit_of_or_eq (allLT_spec h x.val x.isLt) hr

theorem subpropR {R S : Nat} (h : (R ||| S == S) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true → (row n S x.val).testBit y.val = true := by
  intro x y hr
  rw [row_testBit y.isLt] at hr ⊢
  exact testBit_of_or_eq h hr

theorem inverseR {R S : Nat}
    (h : allLT n (fun x => allLT n (fun y => (row n R x).testBit y == (row n S y).testBit x)) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true ↔ (row n S y.val).testBit x.val = true := by
  intro x y
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  have e : (row n R x.val).testBit y.val = (row n S y.val).testBit x.val := by simpa using this
  rw [e]

theorem symmR {R : Nat}
    (h : allLT n (fun x => allLT n (fun y => !(row n R x).testBit y || (row n R y).testBit x)) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true → (row n R y.val).testBit x.val = true := by
  intro x y hr
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simpa [hr] using this

theorem asymmR {R : Nat}
    (h : allLT n (fun x => allLT n (fun y => !(row n R x).testBit y || !(row n R y).testBit x)) = true) :
    ∀ x y : Fin n, (row n R x.val).testBit y.val = true → ¬ (row n R y.val).testBit x.val = true := by
  intro x y hr
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simpa [hr] using this

theorem reflR {R : Nat} (h : allLT n (fun x => (row n R x).testBit x) = true) :
    ∀ x : Fin n, (row n R x.val).testBit x.val = true :=
  fun x => allLT_spec h x.val x.isLt

theorem irreflR {R : Nat} (h : allLT n (fun x => !(row n R x).testBit x) = true) :
    ∀ x : Fin n, ¬ (row n R x.val).testBit x.val = true := by
  intro x hr
  have := allLT_spec h x.val x.isLt
  simp [hr] at this

/-- Composition `R ∘ S ⊆ T`: if `R x y` then row `y` of `S` is inside row `x` of `T`. -/
theorem chainR {R S T : Nat}
    (h : allLT n (fun x => allLT n (fun y =>
      !(row n R x).testBit y || (row n S y ||| row n T x == row n T x))) = true) :
    ∀ x y z : Fin n, (row n R x.val).testBit y.val = true → (row n S y.val).testBit z.val = true →
      (row n T x.val).testBit z.val = true := by
  intro x y z hr hs
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simp only [hr, Bool.not_true, Bool.false_or] at this
  exact testBit_of_or_eq this hs

theorem funcR {R : Nat}
    (h : allLT n (fun x => decide ((bits n (row n R x)).length ≤ 1)) = true) :
    ∀ x y z : Fin n, (row n R x.val).testBit y.val = true → (row n R x.val).testBit z.val = true → y = z := by
  intro x y z hy hz
  have hc := allLT_spec h x.val x.isLt
  simp only [decide_eq_true_eq] at hc
  exact Fin.ext (eq_of_mem_of_length_le_one hc (mem_bits y.isLt hy) (mem_bits z.isLt hz))

theorem maxqR {A R D k : Nat}
    (h : allLT n (fun x => !A.testBit x || decide ((bits n (row n R x &&& D)).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, (row n R x.val).testBit y.val = true ∧ D.testBit y.val = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (row n R x.val &&& D) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2⟩ := hys y hy
    exact mem_bits y.isLt (by rw [Nat.testBit_and, h1, h2]; rfl)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

theorem maxuR {A R k : Nat}
    (h : allLT n (fun x => !A.testBit x || decide ((bits n (row n R x)).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, (row n R x.val).testBit y.val = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (row n R x.val) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact mem_bits y.isLt (hys y hy)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

/-- `A ⊑ ∃R.D`: every row of a member of `A` meets `D`. -/
theorem someR {A R D : Nat}
    (h : allLT n (fun x => !A.testBit x || !(row n R x &&& D == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y : Fin n, (row n R x.val).testBit y.val = true ∧ D.testBit y.val = true := by
  intro x hx
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨⟨i, testBit_lt_of_row hi.1⟩, hi.1, hi.2⟩

/-- `A ⊑ ∀R.D`: every row of a member of `A` lies inside `D`. -/
theorem allR {A R D : Nat}
    (h : allLT n (fun x => !A.testBit x || (row n R x ||| D == D)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∀ y : Fin n, (row n R x.val).testBit y.val = true → D.testBit y.val = true := by
  intro x hx y hr
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or] at hc
  exact testBit_of_or_eq hc hr

/-- `A ⊑ ¬∃R.D`: no row of a member of `A` meets `D`. -/
theorem noneR {A R D : Nat}
    (h : allLT n (fun x => !A.testBit x || (row n R x &&& D == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ¬ ∃ y : Fin n, (row n R x.val).testBit y.val = true ∧ D.testBit y.val = true := by
  intro x hx ⟨y, hr, hd⟩
  have hc := allLT_spec h x.val x.isLt
  simp only [hx, Bool.not_true, Bool.false_or] at hc
  exact not_both_of_and_eq_zero hc hr hd

theorem eq_mask {C U : Nat} (h : (C == U) = true) :
    ∀ x : Fin n, C.testBit x.val = true ↔ U.testBit x.val = true := by
  have : C = U := by simpa using h
  subst this; intro _; exact Iff.rfl

theorem key2R {C P Q : Nat}
    (h : allLT n (fun a => allLT n (fun b =>
      !(C.testBit a && C.testBit b && !(row n P a &&& row n P b == 0) && !(row n Q a &&& row n Q b == 0))
      || a == b)) = true) :
    ∀ a b v0 v1 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      (row n P a.val).testBit v0.val = true → (row n P b.val).testBit v0.val = true →
      (row n Q a.val).testBit v1.val = true → (row n Q b.val).testBit v1.val = true → a = b := by
  intro a b v0 v1 ca cb pa pb qa qb
  rw [row_testBit v0.isLt] at pa pb; rw [row_testBit v1.isLt] at qa qb
  exact DUL.Kit.key2 h a b v0 v1 ca cb pa pb qa qb

theorem key3R {C P Q R : Nat}
    (h : allLT n (fun a => allLT n (fun b =>
      !(C.testBit a && C.testBit b && !(row n P a &&& row n P b == 0) &&
        !(row n Q a &&& row n Q b == 0) && !(row n R a &&& row n R b == 0))
      || a == b)) = true) :
    ∀ a b v0 v1 v2 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      (row n P a.val).testBit v0.val = true → (row n P b.val).testBit v0.val = true →
      (row n Q a.val).testBit v1.val = true → (row n Q b.val).testBit v1.val = true →
      (row n R a.val).testBit v2.val = true → (row n R b.val).testBit v2.val = true → a = b := by
  intro a b v0 v1 v2 ca cb pa pb qa qb ra rb
  rw [row_testBit v0.isLt] at pa pb; rw [row_testBit v1.isLt] at qa qb
  rw [row_testBit v2.isLt] at ra rb
  exact DUL.Kit.key3 h a b v0 v1 v2 ca cb pa pb qa qb ra rb

end Rows

/-! Unions of class masks, read as disjunctions. -/

theorem or2 {A B i : Nat} : (A ||| B).testBit i = true ↔ (A.testBit i = true ∨ B.testBit i = true) := by
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem or3 {A B C i : Nat} :
    (A ||| (B ||| C)).testBit i = true ↔ (A.testBit i = true ∨ B.testBit i = true ∨ C.testBit i = true) := by
  rw [or2, or2]

theorem or4 {A B C D i : Nat} :
    (A ||| (B ||| (C ||| D))).testBit i = true ↔
      (A.testBit i = true ∨ B.testBit i = true ∨ C.testBit i = true ∨ D.testBit i = true) := by
  rw [or2, or2, or2]

theorem or5 {A B C D F i : Nat} :
    (A ||| (B ||| (C ||| (D ||| F)))).testBit i = true ↔
      (A.testBit i = true ∨ B.testBit i = true ∨ C.testBit i = true ∨ D.testBit i = true ∨
        F.testBit i = true) := by
  rw [or2, or2, or2, or2]

/-! ## List-of-rows form

The models of the DOLCE branches and of the bridge store each object property as the list of its
rows (one small natural number per element), and read `p x y` as `(rw R x).testBit y`. The
checks below walk the list, so each row reaches the kernel as a literal: no big-number shifts, and
no row is recomputed inside an inner loop. Lookups `rw S y` happen only behind a set bit. -/

/-- Row `i` of a matrix given as a list of rows (0 past the end). -/
def rw (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- `allRowsIx l ix f` checks `f i r` for the rows `r` of `l` paired with the indices `i` of `ix`.
The indices come from a list (`List.range n`), so they reach the kernel as literals: an
accumulated `i + 1` would be re-evaluated, at a cost linear in `i`, every time it is used. -/
def allRowsIx : List Nat → List Nat → (Nat → Nat → Bool) → Bool
  | r :: rs, i :: is, f => f i r && allRowsIx rs is f
  | _, _, _ => true

def allRows2Ix : List Nat → List Nat → List Nat → (Nat → Nat → Nat → Bool) → Bool
  | r :: rs, s :: ss, i :: is, f => f i r s && allRows2Ix rs ss is f
  | _, _, _, _ => true

/-- A check over all `n` rows of `l` (and that `l` has `n` rows). -/
def chk (n : Nat) (l : List Nat) (f : Nat → Nat → Bool) : Bool :=
  l.length == n && allRowsIx l (List.range n) f

def chk2 (n : Nat) (l₁ l₂ : List Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  l₁.length == n && l₂.length == n && allRows2Ix l₁ l₂ (List.range n) f

theorem allRowsIx_spec : ∀ {l ix : List Nat} {f : Nat → Nat → Bool},
    allRowsIx l ix f = true → ∀ j, j < l.length → j < ix.length → f (rw ix j) (rw l j) = true
  | [], _, _, _, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | r :: rs, i :: is, f, h, j, hj1, hj2 => by
    simp only [allRowsIx, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [rw] using h.1
    | succ j =>
      have := allRowsIx_spec h.2 j (by simpa using hj1) (by simpa using hj2)
      simpa [rw] using this

theorem allRows2Ix_spec : ∀ {l₁ l₂ ix : List Nat} {f : Nat → Nat → Nat → Bool},
    allRows2Ix l₁ l₂ ix f = true → ∀ j, j < l₁.length → j < l₂.length → j < ix.length →
      f (rw ix j) (rw l₁ j) (rw l₂ j) = true
  | [], _, _, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], _, _, _, j, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _ :: _, [], _, _, j, _, _, hj => absurd hj (Nat.not_lt_zero j)
  | r :: rs, s :: ss, i :: is, f, h, j, hj1, hj2, hj3 => by
    simp only [allRows2Ix, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [rw] using h.1
    | succ j =>
      have := allRows2Ix_spec h.2 j (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)
      simpa [rw] using this

theorem rw_range {n j : Nat} (h : j < n) : rw (List.range n) j = j := by
  simp [rw, List.getD_eq_getElem?_getD, List.getElem?_range h]

theorem chk_spec {n : Nat} {l : List Nat} {f : Nat → Nat → Bool} (h : chk n l f = true) :
    ∀ x : Fin n, f x.val (rw l x.val) = true := by
  intro x
  simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
  have := allRowsIx_spec h.2 x.val (by rw [h.1]; exact x.isLt) (by simpa using x.isLt)
  rwa [rw_range x.isLt] at this

theorem chk2_spec {n : Nat} {l₁ l₂ : List Nat} {f : Nat → Nat → Nat → Bool} (h : chk2 n l₁ l₂ f = true) :
    ∀ x : Fin n, f x.val (rw l₁ x.val) (rw l₂ x.val) = true := by
  intro x
  simp only [chk2, Bool.and_eq_true, beq_iff_eq] at h
  have := allRows2Ix_spec h.2 x.val (by rw [h.1.1]; exact x.isLt) (by rw [h.1.2]; exact x.isLt)
    (by simpa using x.isLt)
  rwa [rw_range x.isLt] at this

theorem mem_bits_iff {n m i : Nat} : i ∈ bits n m ↔ i < n ∧ m.testBit i = true := by
  rw [bits, List.mem_filter, mem_rng]

theorem bits_nodup (n m : Nat) : (bits n m).Nodup :=
  List.Pairwise.filter _ (rng_nodup n)

section ListRows
variable {n : Nat}

theorem domainL {R : List Nat} {D : Nat} (h : chk n R (fun x r => r == 0 || D.testBit x) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → D.testBit x.val = true := by
  intro x y hr
  have hx := chk_spec h x
  have hz : (rw R x.val == 0) = false := ne_zero_of_testBit hr
  simpa [hz] using hx

theorem rangeL {R : List Nat} {D : Nat} (h : chk n R (fun _ r => r ||| D == D) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → D.testBit y.val = true :=
  fun x _ hr => testBit_of_or_eq (chk_spec h x) hr

theorem subpropL {R S : List Nat} (h : chk2 n R S (fun _ r s => r ||| s == s) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → (rw S x.val).testBit y.val = true :=
  fun x _ hr => testBit_of_or_eq (chk2_spec h x) hr

/-- `R x y → S y x`, checked edge by edge (a lookup of `S`'s row only behind a set bit). -/
theorem flipL {R S : List Nat}
    (h : chk n R (fun x r => allLT n (fun y => !r.testBit y || (rw S y).testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → (rw S y.val).testBit x.val = true := by
  intro x y hr
  have := allLT_spec (chk_spec h x) y.val y.isLt
  simpa [hr] using this

/-! Edge-list witnesses. A row `r` comes with the list `ys` of its set bits (`r = orAll ys`), so
a check can run over the edges only. -/

def orAll : List Nat → Nat
  | [] => 0
  | y :: ys => (1 <<< y) ||| orAll ys

theorem testBit_orAll : ∀ (ys : List Nat) (z : Nat), (orAll ys).testBit z = true → z ∈ ys
  | [], z, h => by simp [orAll] at h
  | y :: ys, z, h => by
    simp only [orAll, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (testBit_orAll ys z h)

def rwE (l : List (List Nat)) (i : Nat) : List Nat := l.getD i []

def allRowsE : List Nat → List (List Nat) → List Nat → (Nat → Nat → List Nat → Bool) → Bool
  | r :: rs, e :: es, i :: is, f => f i r e && allRowsE rs es is f
  | _, _, _, _ => true

def chkE (n : Nat) (l : List Nat) (el : List (List Nat)) (f : Nat → Nat → List Nat → Bool) : Bool :=
  l.length == n && el.length == n && allRowsE l el (List.range n) f

theorem allRowsE_spec : ∀ {l : List Nat} {el : List (List Nat)} {ix : List Nat} {f : Nat → Nat → List Nat → Bool},
    allRowsE l el ix f = true → ∀ j, j < l.length → j < el.length → j < ix.length →
      f (rw ix j) (rw l j) (rwE el j) = true
  | [], _, _, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], _, _, _, j, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _ :: _, [], _, _, j, _, _, hj => absurd hj (Nat.not_lt_zero j)
  | r :: rs, e :: es, i :: is, f, h, j, hj1, hj2, hj3 => by
    simp only [allRowsE, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [rw, rwE] using h.1
    | succ j =>
      have := allRowsE_spec h.2 j (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)
      simpa [rw, rwE] using this

theorem chkE_spec {n : Nat} {l : List Nat} {el : List (List Nat)} {f : Nat → Nat → List Nat → Bool}
    (h : chkE n l el f = true) : ∀ x : Fin n, f x.val (rw l x.val) (rwE el x.val) = true := by
  intro x
  simp only [chkE, Bool.and_eq_true, beq_iff_eq] at h
  have := allRowsE_spec h.2 x.val (by rw [h.1.1]; exact x.isLt) (by rw [h.1.2]; exact x.isLt)
    (by simpa using x.isLt)
  rwa [rw_range x.isLt] at this

def allRowsE2 : List Nat → List Nat → List (List Nat) → List Nat → (Nat → Nat → Nat → List Nat → Bool) → Bool
  | r :: rs, t :: ts, e :: es, i :: is, f => f i r t e && allRowsE2 rs ts es is f
  | _, _, _, _, _ => true

def chkE2 (n : Nat) (l t : List Nat) (el : List (List Nat)) (f : Nat → Nat → Nat → List Nat → Bool) : Bool :=
  l.length == n && t.length == n && el.length == n && allRowsE2 l t el (List.range n) f

theorem allRowsE2_spec : ∀ {l t : List Nat} {el : List (List Nat)} {ix : List Nat}
    {f : Nat → Nat → Nat → List Nat → Bool},
    allRowsE2 l t el ix f = true → ∀ j, j < l.length → j < t.length → j < el.length → j < ix.length →
      f (rw ix j) (rw l j) (rw t j) (rwE el j) = true
  | [], _, _, _, _, _, j, hj, _, _, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], _, _, _, _, j, _, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _ :: _, [], _, _, _, j, _, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _ :: _, _ :: _, [], _, _, j, _, _, _, hj => absurd hj (Nat.not_lt_zero j)
  | r :: rs, t :: ts, e :: es, i :: is, f, h, j, hj1, hj2, hj3, hj4 => by
    simp only [allRowsE2, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [rw, rwE] using h.1
    | succ j =>
      have := allRowsE2_spec h.2 j (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)
        (by simpa using hj4)
      simpa [rw, rwE] using this

theorem chkE2_spec {n : Nat} {l t : List Nat} {el : List (List Nat)} {f : Nat → Nat → Nat → List Nat → Bool}
    (h : chkE2 n l t el f = true) : ∀ x : Fin n, f x.val (rw l x.val) (rw t x.val) (rwE el x.val) = true := by
  intro x
  simp only [chkE2, Bool.and_eq_true, beq_iff_eq] at h
  have := allRowsE2_spec h.2 x.val (by rw [h.1.1.1]; exact x.isLt) (by rw [h.1.1.2]; exact x.isLt)
    (by rw [h.1.2]; exact x.isLt) (by simpa using x.isLt)
  rwa [rw_range x.isLt] at this

/-- The generic edge-wise check: `g x r y` for every edge `x → y` of `R` (with `r` row `x`). -/
theorem edgeE {n : Nat} {R : List Nat} {ER : List (List Nat)} {g : Nat → Nat → Nat → Bool}
    (h : chkE n R ER (fun x r ys => r == orAll ys && ys.all (g x r)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → g x.val (rw R x.val) y.val = true := by
  intro x y hr
  have hx := chkE_spec h x
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
  rw [hx.1] at hr
  exact hx.2 _ (testBit_orAll _ _ hr)

/-- The same, with the row `t` of a second matrix at hand. -/
theorem edgeE2 {n : Nat} {R T : List Nat} {ER : List (List Nat)} {g : Nat → Nat → Nat → Bool}
    (h : chkE2 n R T ER (fun _ r t ys => r == orAll ys && ys.all (g r t)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → g (rw R x.val) (rw T x.val) y.val = true := by
  intro x y hr
  have hx := chkE2_spec h x
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
  rw [hx.1] at hr
  exact hx.2 _ (testBit_orAll _ _ hr)

theorem asymmE {n : Nat} {R : List Nat} {ER : List (List Nat)}
    (h : chkE n R ER (fun x r ys => r == orAll ys && ys.all (fun y => !(rw R y).testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → ¬ (rw R y.val).testBit x.val = true := by
  intro x y hr
  have := edgeE (g := fun x _ y => !(rw R y).testBit x) h x y hr
  simpa using this

/-- `R ∘ S ⊆ T`, over the edges of `R`. -/
theorem chainE {n : Nat} {R S T : List Nat} {ER : List (List Nat)}
    (h : chkE2 n R T ER (fun _ r t ys => r == orAll ys && ys.all (fun y => rw S y ||| t == t)) = true) :
    ∀ x y z : Fin n, (rw R x.val).testBit y.val = true → (rw S y.val).testBit z.val = true →
      (rw T x.val).testBit z.val = true := by
  intro x y z hr hs
  have := edgeE2 (g := fun _ t y => rw S y ||| t == t) h x y hr
  exact testBit_of_or_eq (by simpa using this) hs

/-- `R⁻ ∘ S ⊆ T`: walk the rows `y` of `R` and `S` together, over the edges of `R`. -/
theorem chainInv1E {n : Nat} {R S T : List Nat} {ER : List (List Nat)}
    (h : chkE2 n R S ER (fun _ r s xs => r == orAll xs && xs.all (fun x => s ||| rw T x == rw T x)) = true) :
    ∀ x y z : Fin n, (rw R y.val).testBit x.val = true → (rw S y.val).testBit z.val = true →
      (rw T x.val).testBit z.val = true := by
  intro x y z hr hs
  have := edgeE2 (g := fun _ s x => s ||| rw T x == rw T x) h y x hr
  exact testBit_of_or_eq (by simpa using this) hs

/-- `R ⊆ Sᵀ`, checked over the edges of `R` only. -/
theorem flipE {n : Nat} {R S : List Nat} {ER : List (List Nat)}
    (h : chkE n R ER (fun x r ys => r == orAll ys && ys.all (fun y => (rw S y).testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → (rw S y.val).testBit x.val = true := by
  intro x y hr
  have hx := chkE_spec h x
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
  rw [hx.1] at hr
  exact hx.2 _ (testBit_orAll _ _ hr)

theorem inverseE {n : Nat} {R S : List Nat} {ER ES : List (List Nat)}
    (h₁ : chkE n R ER (fun x r ys => r == orAll ys && ys.all (fun y => (rw S y).testBit x)) = true)
    (h₂ : chkE n S ES (fun x r ys => r == orAll ys && ys.all (fun y => (rw R y).testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true ↔ (rw S y.val).testBit x.val = true :=
  fun x y => ⟨flipE h₁ x y, flipE h₂ y x⟩

/-- Inverse properties, by a double walk over the two row lists (no row look-up inside the
inner loop, so the cost is `n²` bit tests rather than `n³` list steps). -/
theorem inverseL {R S : List Nat}
    (h : chk n R (fun x r => chk n S (fun y s => r.testBit y == s.testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true ↔ (rw S y.val).testBit x.val = true := by
  intro x y
  have := chk_spec (chk_spec h x) y
  simp only [beq_iff_eq] at this
  rw [this]

theorem asymmL {R : List Nat}
    (h : chk n R (fun x r => allLT n (fun y => !r.testBit y || !(rw R y).testBit x)) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → ¬ (rw R y.val).testBit x.val = true := by
  intro x y hr
  have := allLT_spec (chk_spec h x) y.val y.isLt
  simpa [hr] using this

theorem reflL {R : List Nat} (h : chk n R (fun x r => r.testBit x) = true) :
    ∀ x : Fin n, (rw R x.val).testBit x.val = true := chk_spec h

theorem irreflL {R : List Nat} (h : chk n R (fun x r => !r.testBit x) = true) :
    ∀ x : Fin n, ¬ (rw R x.val).testBit x.val = true := by
  intro x hr
  have := chk_spec h x
  simp [hr] at this

/-- `R ∘ S ⊆ T`. -/
theorem chainL {R S T : List Nat}
    (h : chk2 n R T (fun _ r t => allLT n (fun y => !r.testBit y || (rw S y ||| t == t))) = true) :
    ∀ x y z : Fin n, (rw R x.val).testBit y.val = true → (rw S y.val).testBit z.val = true →
      (rw T x.val).testBit z.val = true := by
  intro x y z hr hs
  have := allLT_spec (chk2_spec h x) y.val y.isLt
  simp only [hr, Bool.not_true, Bool.false_or] at this
  exact testBit_of_or_eq this hs

/-- `R⁻ ∘ S ⊆ T`: walk the rows `y` of `R` and `S` together. -/
theorem chainInv1L {R S T : List Nat}
    (h : chk2 n R S (fun _ r s => allLT n (fun x => !r.testBit x || (s ||| rw T x == rw T x))) = true) :
    ∀ x y z : Fin n, (rw R y.val).testBit x.val = true → (rw S y.val).testBit z.val = true →
      (rw T x.val).testBit z.val = true := by
  intro x y z hr hs
  have := allLT_spec (chk2_spec h y) x.val x.isLt
  simp only [hr, Bool.not_true, Bool.false_or] at this
  exact testBit_of_or_eq this hs

theorem funcL {R : List Nat} (h : chk n R (fun _ r => decide ((bits n r).length ≤ 1)) = true) :
    ∀ x y z : Fin n, (rw R x.val).testBit y.val = true → (rw R x.val).testBit z.val = true → y = z := by
  intro x y z hy hz
  have hc := chk_spec h x
  simp only [decide_eq_true_eq] at hc
  exact Fin.ext (eq_of_mem_of_length_le_one hc (mem_bits y.isLt hy) (mem_bits z.isLt hz))

theorem maxqL {A D k : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || decide ((bits n (r &&& D)).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, (rw R x.val).testBit y.val = true ∧ D.testBit y.val = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (rw R x.val &&& D) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2⟩ := hys y hy
    exact mem_bits y.isLt (by rw [Nat.testBit_and, h1, h2]; rfl)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

theorem maxuL {A k : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || decide ((bits n r).length ≤ k)) = true) :
    ∀ x : Fin n, A.testBit x.val = true → ∀ ys : List (Fin n), ys.Nodup →
      (∀ y ∈ ys, (rw R x.val).testBit y.val = true) → ys.length ≤ k := by
  intro x hx ys hnd hys
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hsub : ∀ v ∈ ys.map Fin.val, v ∈ bits n (rw R x.val) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact mem_bits y.isLt (hys y hy)
  have := nodup_length_le (nodup_map_val hnd) hsub
  rw [List.length_map] at this
  omega

/-- At least two, in the nested form `∃ y1, m y1 ∧ ∃ y2, m y2 ∧ y2 ≠ y1`. -/
theorem min2L {A D : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || decide (2 ≤ (bits n (r &&& D)).length)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y1 : Fin n, ((rw R x.val).testBit y1.val = true ∧ D.testBit y1.val = true) ∧
        ∃ y2 : Fin n, ((rw R x.val).testBit y2.val = true ∧ D.testBit y2.val = true) ∧ y2 ≠ y1 := by
  intro x hx
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hnd := bits_nodup n (rw R x.val &&& D)
  generalize hl : bits n (rw R x.val &&& D) = l at hc hnd
  match l, hc, hnd with
  | a :: b :: _, _, hnd =>
    have ha : a ∈ bits n (rw R x.val &&& D) := by rw [hl]; simp
    have hb : b ∈ bits n (rw R x.val &&& D) := by rw [hl]; simp
    rw [mem_bits_iff, Nat.testBit_and, Bool.and_eq_true] at ha hb
    have hab : a ≠ b := by
      intro e; subst e; simp [List.nodup_cons] at hnd
    exact ⟨⟨a, ha.1⟩, ha.2, ⟨b, hb.1⟩, hb.2, fun e => hab (congrArg Fin.val e).symm⟩

/-- At least three, nested form. -/
theorem min3L {A D : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || decide (3 ≤ (bits n (r &&& D)).length)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y1 : Fin n, ((rw R x.val).testBit y1.val = true ∧ D.testBit y1.val = true) ∧
        ∃ y2 : Fin n, ((rw R x.val).testBit y2.val = true ∧ D.testBit y2.val = true) ∧ y2 ≠ y1 ∧
          ∃ y3 : Fin n, ((rw R x.val).testBit y3.val = true ∧ D.testBit y3.val = true) ∧ y3 ≠ y1 ∧ y3 ≠ y2 := by
  intro x hx
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hnd := bits_nodup n (rw R x.val &&& D)
  generalize hl : bits n (rw R x.val &&& D) = l at hc hnd
  match l, hc, hnd with
  | a :: b :: c :: _, _, hnd =>
    have ha : a ∈ bits n (rw R x.val &&& D) := by rw [hl]; simp
    have hb : b ∈ bits n (rw R x.val &&& D) := by rw [hl]; simp
    have hc' : c ∈ bits n (rw R x.val &&& D) := by rw [hl]; simp
    rw [mem_bits_iff, Nat.testBit_and, Bool.and_eq_true] at ha hb hc'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, hac, -⟩, ⟨hbc, -⟩, -⟩ := hnd
    refine ⟨⟨a, ha.1⟩, ha.2, ⟨b, hb.1⟩, hb.2, fun e => hab (congrArg Fin.val e).symm,
      ⟨c, hc'.1⟩, hc'.2, fun e => hac (congrArg Fin.val e).symm, fun e => hbc (congrArg Fin.val e).symm⟩

/-- At least two, in DUL's flat form `∃ y1 y2, y1 ≠ y2 ∧ R x y1 ∧ D y1 ∧ R x y2 ∧ D y2`. -/
theorem min2FlatL {A D : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || decide (2 ≤ (bits n (r &&& D)).length)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y1 y2 : Fin n, y1 ≠ y2 ∧ (rw R x.val).testBit y1.val = true ∧ D.testBit y1.val = true ∧
        (rw R x.val).testBit y2.val = true ∧ D.testBit y2.val = true := by
  intro x hx
  obtain ⟨y1, ⟨h1, d1⟩, y2, ⟨h2, d2⟩, ne⟩ := min2L h x hx
  exact ⟨y1, y2, fun e => ne e.symm, h1, d1, h2, d2⟩

theorem lt_of_testBit_mask {D i : Nat} (hD : D < 2 ^ n) (h : D.testBit i = true) : i < n := by
  apply Decidable.byContradiction
  intro hi
  have : D < 2 ^ i := Nat.lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  exact Bool.noConfusion h

/-- `A ⊑ ∃R.D`. -/
theorem someL {A D : Nat} {R : List Nat} (hD : decide (D < 2 ^ n) = true)
    (h : chk n R (fun x r => !A.testBit x || !(r &&& D == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y : Fin n, (rw R x.val).testBit y.val = true ∧ D.testBit y.val = true := by
  intro x hx
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨⟨i, lt_of_testBit_mask (of_decide_eq_true hD) hi.2⟩, hi.1, hi.2⟩

/-- Union of the rows `i` (from `i₀` on) with `D.testBit i`. -/
def unionSel : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | r :: rs, i, D => (if D.testBit i then r else 0) ||| unionSel rs (i + 1) D

theorem unionSel_spec : ∀ {l : List Nat} {i D z : Nat}, (unionSel l i D).testBit z = true →
    ∃ j, j < l.length ∧ D.testBit (i + j) = true ∧ (rw l j).testBit z = true
  | [], _, _, _, h => by simp [unionSel] at h
  | r :: rs, i, D, z, h => by
    simp only [unionSel, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · by_cases hd : D.testBit i = true
      · exact ⟨0, by simp, by simpa using hd, by simpa [rw, hd] using h⟩
      · simp [hd] at h
    · obtain ⟨j, hj, hd, hr⟩ := unionSel_spec h
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e] at hd
      exact ⟨j + 1, by simpa using hj, hd, by simpa [rw] using hr⟩

/-- `A ⊑ ∃R⁻.D`: the rows of the members of `D` cover `A`. -/
theorem someInvL {A D : Nat} {R : List Nat} (hl : (R.length == n) = true)
    (h : (A ||| unionSel R 0 D == unionSel R 0 D) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∃ y : Fin n, (rw R y.val).testBit x.val = true ∧ D.testBit y.val = true := by
  intro x hx
  obtain ⟨j, hj, hd, hr⟩ := unionSel_spec (testBit_of_or_eq h hx)
  have hn : R.length = n := by simpa using hl
  exact ⟨⟨j, hn ▸ hj⟩, hr, by simpa using hd⟩

/-- `A ⊑ ∀R.D`. -/
theorem allL {A D : Nat} {R : List Nat} (h : chk n R (fun x r => !A.testBit x || (r ||| D == D)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∀ y : Fin n, (rw R x.val).testBit y.val = true → D.testBit y.val = true := by
  intro x hx y hr
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or] at hc
  exact testBit_of_or_eq hc hr

/-- `A ⊑ ∀R⁻.D`: every row of a non-member of `D` misses `A`. -/
theorem allInvL {A D : Nat} {R : List Nat} (h : chk n R (fun y r => D.testBit y || (r &&& A == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ∀ y : Fin n, (rw R y.val).testBit x.val = true → D.testBit y.val = true := by
  intro x hx y hr
  have hc := chk_spec h y
  cases hd : D.testBit y.val
  · simp only [hd, Bool.false_or] at hc
    exact absurd hx (fun hx => not_both_of_and_eq_zero hc hr hx)
  · rfl

/-- `A ⊑ ¬∃R.D`. -/
theorem noneL {A D : Nat} {R : List Nat} (h : chk n R (fun x r => !A.testBit x || (r &&& D == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ¬ ∃ y : Fin n, (rw R x.val).testBit y.val = true ∧ D.testBit y.val = true := by
  intro x hx ⟨y, hr, hd⟩
  have hc := chk_spec h x
  simp only [hx, Bool.not_true, Bool.false_or] at hc
  exact not_both_of_and_eq_zero hc hr hd

/-- `A ⊑ ¬∃R⁻.D`. -/
theorem noneInvL {A D : Nat} {R : List Nat} (h : chk n R (fun y r => !D.testBit y || (r &&& A == 0)) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      ¬ ∃ y : Fin n, (rw R y.val).testBit x.val = true ∧ D.testBit y.val = true := by
  intro x hx ⟨y, hr, hd⟩
  have hc := chk_spec h y
  simp only [hd, Bool.not_true, Bool.false_or] at hc
  exact not_both_of_and_eq_zero hc hr hx

/-- `∃R.D ⊑ C` (the right-to-left half of `C ≡ ∃R.D`). -/
theorem someRevL {C D : Nat} {R : List Nat} (h : chk n R (fun x r => (r &&& D == 0) || C.testBit x) = true) :
    ∀ x : Fin n, (∃ y : Fin n, (rw R x.val).testBit y.val = true ∧ D.testBit y.val = true) →
      C.testBit x.val = true := by
  intro x ⟨y, hr, hd⟩
  have hc := chk_spec h x
  have hz : (rw R x.val &&& D == 0) = false := ne_zero_of_testBit (i := y.val)
    (by rw [Nat.testBit_and, hr, hd]; rfl)
  simpa [hz] using hc

/-- `A ⊓ ∃R.D ⊑ C`. -/
theorem andSomeRevL {A C D : Nat} {R : List Nat}
    (h : chk n R (fun x r => !A.testBit x || (r &&& D == 0) || C.testBit x) = true) :
    ∀ x : Fin n, A.testBit x.val = true →
      (∃ y : Fin n, (rw R x.val).testBit y.val = true ∧ D.testBit y.val = true) → C.testBit x.val = true := by
  intro x hx ⟨y, hr, hd⟩
  have hc := chk_spec h x
  have hz : (rw R x.val &&& D == 0) = false := ne_zero_of_testBit (i := y.val)
    (by rw [Nat.testBit_and, hr, hd]; rfl)
  simpa [hx, hz] using hc

theorem key2L {C : Nat} {P Q : List Nat}
    (h : chk n P (fun a pa => !C.testBit a || allLT n (fun b =>
      !C.testBit b || a == b || (pa &&& rw P b == 0) || (rw Q a &&& rw Q b == 0))) = true) :
    ∀ a b v0 v1 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      (rw P a.val).testBit v0.val = true → (rw P b.val).testBit v0.val = true →
      (rw Q a.val).testBit v1.val = true → (rw Q b.val).testBit v1.val = true → a = b := by
  intro a b v0 v1 ca cb pa pb qa qb
  have hc0 := chk_spec h a
  simp only [ca, Bool.not_true, Bool.false_or] at hc0
  have hc := allLT_spec hc0 b.val b.isLt
  have hP : (rw P a.val &&& rw P b.val == 0) = false := ne_zero_of_testBit (i := v0.val)
    (by rw [Nat.testBit_and, pa, pb]; rfl)
  have hQ : (rw Q a.val &&& rw Q b.val == 0) = false := ne_zero_of_testBit (i := v1.val)
    (by rw [Nat.testBit_and, qa, qb]; rfl)
  simp only [ca, cb, hP, hQ, Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_false, beq_iff_eq] at hc
  exact Fin.ext hc

theorem key3L {C : Nat} {P Q R : List Nat}
    (h : chk n P (fun a pa => !C.testBit a || allLT n (fun b =>
      !C.testBit b || a == b || (pa &&& rw P b == 0) || (rw Q a &&& rw Q b == 0) ||
        (rw R a &&& rw R b == 0))) = true) :
    ∀ a b v0 v1 v2 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      (rw P a.val).testBit v0.val = true → (rw P b.val).testBit v0.val = true →
      (rw Q a.val).testBit v1.val = true → (rw Q b.val).testBit v1.val = true →
      (rw R a.val).testBit v2.val = true → (rw R b.val).testBit v2.val = true → a = b := by
  intro a b v0 v1 v2 ca cb pa pb qa qb ra rb
  have hc0 := chk_spec h a
  simp only [ca, Bool.not_true, Bool.false_or] at hc0
  have hc := allLT_spec hc0 b.val b.isLt
  have hP : (rw P a.val &&& rw P b.val == 0) = false := ne_zero_of_testBit (i := v0.val)
    (by rw [Nat.testBit_and, pa, pb]; rfl)
  have hQ : (rw Q a.val &&& rw Q b.val == 0) = false := ne_zero_of_testBit (i := v1.val)
    (by rw [Nat.testBit_and, qa, qb]; rfl)
  have hR : (rw R a.val &&& rw R b.val == 0) = false := ne_zero_of_testBit (i := v2.val)
    (by rw [Nat.testBit_and, ra, rb]; rfl)
  simp only [ca, cb, hP, hQ, hR, Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_false,
    beq_iff_eq] at hc
  exact Fin.ext hc

/-- `range(R) ⊑ ∃S.D`. -/
theorem rangeSomeL {D : Nat} {R S : List Nat} (hD : decide (D < 2 ^ n) = true)
    (h : chk n R (fun _ r => allLT n (fun y => !r.testBit y || !(rw S y &&& D == 0))) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true →
      ∃ z : Fin n, (rw S y.val).testBit z.val = true ∧ D.testBit z.val = true := by
  intro x y hr
  have hc := allLT_spec (chk_spec h x) y.val y.isLt
  simp only [hr, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨⟨i, lt_of_testBit_mask (of_decide_eq_true hD) hi.2⟩, hi.1, hi.2⟩

/-- `range(R) ⊑ ∃S.D`, over the edges of `R`. -/
theorem rangeSomeE {D : Nat} {R S : List Nat} {ER : List (List Nat)} (hD : decide (D < 2 ^ n) = true)
    (h : chkE n R ER (fun _ r ys => r == orAll ys && ys.all (fun y => !(rw S y &&& D == 0))) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true →
      ∃ z : Fin n, (rw S y.val).testBit z.val = true ∧ D.testBit z.val = true := by
  intro x y hr
  have hc := edgeE (g := fun _ _ y => !(rw S y &&& D == 0)) h x y hr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact ⟨⟨i, lt_of_testBit_mask (of_decide_eq_true hD) hi.2⟩, hi.1, hi.2⟩

end ListRows

end DOLCE.Kit
