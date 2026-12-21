/-
  Kit for checking finite models given as bit vectors.

  A finite domain is `Fin n`. A unary predicate is a natural number `m` read as a bit set
  (`x` is in the set iff `m.testBit x`). A binary relation is a natural number `R` read as an
  `n × n` bit matrix (`(x, y)` is in the relation iff `R.testBit (x * n + y)`).
  Every lemma here turns a Boolean check that the kernel can evaluate (using its built-in
  arbitrary-precision arithmetic) into the first-order statement used by the DUL theory.
  No axioms beyond Lean's core are used.
-/
namespace DUL.Kit

/-- `allLT n f` is `f (n-1) && ... && f 0`. -/
def allLT : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLT k f

/-- `anyLT n f` is `f (n-1) || ... || f 0`. -/
def anyLT : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || anyLT k f

theorem allLT_spec : ∀ {n : Nat} {f : Nat → Bool}, allLT n f = true → ∀ i, i < n → f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, f, h, i, hi => by
    simp only [allLT, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact allLT_spec h.2 i hi
    · subst hi; exact h.1

theorem allLT_of : ∀ {n : Nat} {f : Nat → Bool}, (∀ i, i < n → f i = true) → allLT n f = true
  | 0, _, _ => rfl
  | k + 1, f, h => by
    simp only [allLT, Bool.and_eq_true]
    exact ⟨h k (Nat.lt_succ_self k), allLT_of (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

theorem anyLT_spec : ∀ {n : Nat} {f : Nat → Bool}, anyLT n f = true → ∃ i, i < n ∧ f i = true
  | 0, _, h => by simp [anyLT] at h
  | k + 1, f, h => by
    simp only [anyLT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, Nat.lt_succ_self k, h⟩
    · obtain ⟨i, hi, hf⟩ := anyLT_spec h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

theorem anyLT_of : ∀ {n : Nat} {f : Nat → Bool}, (∃ i, i < n ∧ f i = true) → anyLT n f = true
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | k + 1, f, ⟨i, hi, hf⟩ => by
    simp only [anyLT, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact Or.inr (anyLT_of ⟨i, hi, hf⟩)
    · subst hi; exact Or.inl hf

/-! Decidability of quantifiers over `Fin n`, computed with `allLT`/`anyLT` so that the
kernel can evaluate them efficiently. -/

instance (priority := high) decForallFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ x, P x) :=
  decidable_of_iff (allLT n (fun i => if h : i < n then decide (P ⟨i, h⟩) else true) = true) <| by
    constructor
    · intro h x
      have := allLT_spec h x.val x.isLt
      simpa [x.isLt] using this
    · intro h
      exact allLT_of (fun i hi => by simp [hi, h ⟨i, hi⟩])

instance (priority := high) decExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ x, P x) :=
  decidable_of_iff (anyLT n (fun i => if h : i < n then decide (P ⟨i, h⟩) else false) = true) <| by
    constructor
    · intro h
      obtain ⟨i, hi, hf⟩ := anyLT_spec h
      simp [hi] at hf
      exact ⟨⟨i, hi⟩, hf⟩
    · rintro ⟨x, hx⟩
      exact anyLT_of ⟨x.val, x.isLt, by simp [x.isLt, hx]⟩

/-! Rows of a bit matrix. -/

/-- Row `x` of the `n × n` bit matrix `R`. -/
def row (n R x : Nat) : Nat := (R >>> (x * n)) % 2 ^ n

theorem row_testBit {n R x y : Nat} (hy : y < n) : (row n R x).testBit y = R.testBit (x * n + y) := by
  simp [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hy]

theorem testBit_of_or_eq {a b i : Nat} (h : (a ||| b == b) = true) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have h' : a ||| b = b := by simpa using h
  rw [← h', Nat.testBit_or, ha]; rfl

theorem not_both_of_and_eq_zero {a b i : Nat} (h : (a &&& b == 0) = true)
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have h' : a &&& b = 0 := by simpa using h
  have := Nat.testBit_and a b i
  rw [h', ha, hb, Nat.zero_testBit] at this
  exact Bool.noConfusion this

theorem ne_zero_of_testBit {a i : Nat} (h : a.testBit i = true) : (a == 0) = false := by
  cases hz : (a == 0)
  · rfl
  · have : a = 0 := by simpa using hz
    subst this; simp at h

/-! Templates: each lemma states an OWL axiom shape over a finite model and reduces it to a
Boolean check. `n` is the domain size, class masks and relation matrices are naturals. -/

section Templates
variable {n : Nat}

theorem sub_named {A B : Nat} (h : (A ||| B == B) = true) :
    ∀ x : Fin n, A.testBit x.val = true → B.testBit x.val = true :=
  fun _ hx => testBit_of_or_eq h hx

theorem disj_named {A B : Nat} (h : (A &&& B == 0) = true) :
    ∀ x : Fin n, A.testBit x.val = true → B.testBit x.val = true → False :=
  fun _ ha hb => not_both_of_and_eq_zero h ha hb

theorem subprop {R S : Nat} (h : (R ||| S == S) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → S.testBit (x.val * n + y.val) = true :=
  fun _ _ hr => testBit_of_or_eq h hr

/-- Domain: every non-empty row lies in the domain mask `D`. -/
theorem domain {R D : Nat}
    (h : allLT n (fun x => (row n R x == 0) || D.testBit x) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → D.testBit x.val = true := by
  intro x y hr
  have hx := allLT_spec h x.val x.isLt
  have hz : (row n R x.val == 0) = false := ne_zero_of_testBit (by rw [row_testBit y.isLt]; exact hr)
  simpa [hz] using hx

/-- Range: every row is contained in the range mask `D`. -/
theorem range {R D : Nat}
    (h : allLT n (fun x => (row n R x ||| D == D)) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → D.testBit y.val = true := by
  intro x y hr
  exact testBit_of_or_eq (allLT_spec h x.val x.isLt) (by rw [row_testBit y.isLt]; exact hr)

theorem or_of_testBit_or {A B i : Nat} (h : (A ||| B).testBit i = true) :
    A.testBit i = true ∨ B.testBit i = true := by
  rw [Nat.testBit_or] at h
  simpa [Bool.or_eq_true] using h

theorem domain_or {R A B : Nat}
    (h : allLT n (fun x => (row n R x == 0) || (A ||| B).testBit x) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true →
      (A.testBit x.val = true ∨ B.testBit x.val = true) :=
  fun x y hr => or_of_testBit_or (domain h x y hr)

theorem range_or {R A B : Nat}
    (h : allLT n (fun x => (row n R x ||| (A ||| B) == (A ||| B))) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true →
      (A.testBit y.val = true ∨ B.testBit y.val = true) :=
  fun x y hr => or_of_testBit_or (range h x y hr)

theorem inverse {R S : Nat}
    (h : allLT n (fun x => allLT n (fun y => R.testBit (x * n + y) == S.testBit (y * n + x))) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true ↔ S.testBit (y.val * n + x.val) = true := by
  intro x y
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  have e : R.testBit (x.val * n + y.val) = S.testBit (y.val * n + x.val) := by simpa using this
  rw [e]

theorem symm {R : Nat}
    (h : allLT n (fun x => allLT n (fun y => !R.testBit (x * n + y) || R.testBit (y * n + x))) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → R.testBit (y.val * n + x.val) = true := by
  intro x y hr
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simpa [hr] using this

theorem asymm {R : Nat}
    (h : allLT n (fun x => allLT n (fun y => !R.testBit (x * n + y) || !R.testBit (y * n + x))) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → ¬ R.testBit (y.val * n + x.val) = true := by
  intro x y hr
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simpa [hr] using this

theorem refl {R : Nat} (h : allLT n (fun x => R.testBit (x * n + x)) = true) :
    ∀ x : Fin n, R.testBit (x.val * n + x.val) = true :=
  fun x => allLT_spec h x.val x.isLt

/-- Composition `R ∘ S ⊆ T`, checked row-wise: if `R x y` then `row S y ⊆ row T x`. -/
theorem chain {R S T : Nat}
    (h : allLT n (fun x => allLT n (fun y =>
      !R.testBit (x * n + y) || (row n S y ||| row n T x == row n T x))) = true) :
    ∀ x y z : Fin n, R.testBit (x.val * n + y.val) = true → S.testBit (y.val * n + z.val) = true →
      T.testBit (x.val * n + z.val) = true := by
  intro x y z hr hs
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simp only [hr, Bool.not_true, Bool.false_or] at this
  rw [← row_testBit z.isLt]
  exact testBit_of_or_eq this (by rw [row_testBit z.isLt]; exact hs)

/-- Composition `R⁻ ∘ S ⊆ T` (first step inverted). -/
theorem chain_inv1 {R S T : Nat}
    (h : allLT n (fun x => allLT n (fun y =>
      !R.testBit (y * n + x) || (row n S y ||| row n T x == row n T x))) = true) :
    ∀ x y z : Fin n, R.testBit (y.val * n + x.val) = true → S.testBit (y.val * n + z.val) = true →
      T.testBit (x.val * n + z.val) = true := by
  intro x y z hr hs
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simp only [hr, Bool.not_true, Bool.false_or] at this
  rw [← row_testBit z.isLt]
  exact testBit_of_or_eq this (by rw [row_testBit z.isLt]; exact hs)

theorem trans {R : Nat}
    (h : allLT n (fun x => allLT n (fun y =>
      !R.testBit (x * n + y) || (row n R y ||| row n R x == row n R x))) = true) :
    ∀ x y z : Fin n, R.testBit (x.val * n + y.val) = true → R.testBit (y.val * n + z.val) = true →
      R.testBit (x.val * n + z.val) = true :=
  chain h

/-- Two-property key: two members of `C` sharing a `P`-value and a `Q`-value are equal. -/
theorem key2 {C P Q : Nat}
    (h : allLT n (fun a => allLT n (fun b =>
      !(C.testBit a && C.testBit b && !(row n P a &&& row n P b == 0) && !(row n Q a &&& row n Q b == 0))
      || a == b)) = true) :
    ∀ a b v0 v1 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      P.testBit (a.val * n + v0.val) = true → P.testBit (b.val * n + v0.val) = true →
      Q.testBit (a.val * n + v1.val) = true → Q.testBit (b.val * n + v1.val) = true → a = b := by
  intro a b v0 v1 ca cb pa pb qa qb
  have := allLT_spec (allLT_spec h a.val a.isLt) b.val b.isLt
  have hP : (row n P a.val &&& row n P b.val == 0) = false := ne_zero_of_testBit (i := v0.val)
    (by rw [Nat.testBit_and, row_testBit v0.isLt, row_testBit v0.isLt, pa, pb]; rfl)
  have hQ : (row n Q a.val &&& row n Q b.val == 0) = false := ne_zero_of_testBit (i := v1.val)
    (by rw [Nat.testBit_and, row_testBit v1.isLt, row_testBit v1.isLt, qa, qb]; rfl)
  simp only [ca, cb, hP, hQ, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or,
    beq_iff_eq] at this
  exact Fin.ext this

/-- Three-property key. -/
theorem key3 {C P Q R : Nat}
    (h : allLT n (fun a => allLT n (fun b =>
      !(C.testBit a && C.testBit b && !(row n P a &&& row n P b == 0) &&
        !(row n Q a &&& row n Q b == 0) && !(row n R a &&& row n R b == 0))
      || a == b)) = true) :
    ∀ a b v0 v1 v2 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      P.testBit (a.val * n + v0.val) = true → P.testBit (b.val * n + v0.val) = true →
      Q.testBit (a.val * n + v1.val) = true → Q.testBit (b.val * n + v1.val) = true →
      R.testBit (a.val * n + v2.val) = true → R.testBit (b.val * n + v2.val) = true → a = b := by
  intro a b v0 v1 v2 ca cb pa pb qa qb ra rb
  have := allLT_spec (allLT_spec h a.val a.isLt) b.val b.isLt
  have hP : (row n P a.val &&& row n P b.val == 0) = false := ne_zero_of_testBit (i := v0.val)
    (by rw [Nat.testBit_and, row_testBit v0.isLt, row_testBit v0.isLt, pa, pb]; rfl)
  have hQ : (row n Q a.val &&& row n Q b.val == 0) = false := ne_zero_of_testBit (i := v1.val)
    (by rw [Nat.testBit_and, row_testBit v1.isLt, row_testBit v1.isLt, qa, qb]; rfl)
  have hR : (row n R a.val &&& row n R b.val == 0) = false := ne_zero_of_testBit (i := v2.val)
    (by rw [Nat.testBit_and, row_testBit v2.isLt, row_testBit v2.isLt, ra, rb]; rfl)
  simp only [ca, cb, hP, hQ, hR, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or,
    beq_iff_eq] at this
  exact Fin.ext this

theorem irrefl {R : Nat} (h : allLT n (fun x => !R.testBit (x * n + x)) = true) :
    ∀ x : Fin n, ¬ R.testBit (x.val * n + x.val) = true := by
  intro x hr
  have := allLT_spec h x.val x.isLt
  simp [hr] at this

theorem antisymm {R : Nat}
    (h : allLT n (fun x => allLT n (fun y =>
      !(R.testBit (x * n + y) && R.testBit (y * n + x)) || x == y)) = true) :
    ∀ x y : Fin n, R.testBit (x.val * n + y.val) = true → R.testBit (y.val * n + x.val) = true →
      x = y := by
  intro x y h1 h2
  have := allLT_spec (allLT_spec h x.val x.isLt) y.val y.isLt
  simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact Fin.ext this

end Templates

end DUL.Kit
