/-
  Two model-checking lemmas that `DOLCE/Kit.lean` lacks: disjoint properties and four-place keys. Hand-written.
-/
import DOLCE.Kit

namespace EpistemicCausal.Kit
open DUL.Kit DOLCE.Kit

theorem pdisjL {n : Nat} {R S : List Nat} (h : chk n R (fun x r => r &&& rw S x == 0) = true) :
    ∀ x y : Fin n, (rw R x.val).testBit y.val = true → ¬ (rw S x.val).testBit y.val = true := by
  intro x y hr hs
  have h0 := chk_spec h x
  have := ne_zero_of_testBit (a := rw R x.val &&& rw S x.val) (i := y.val) (by rw [Nat.testBit_and, hr, hs]; rfl)
  simp_all

theorem key4L {n C : Nat} {P Q R S : List Nat}
    (h : chk n P (fun a pa => !C.testBit a || allLT n (fun b =>
      !C.testBit b || a == b || (pa &&& rw P b == 0) || (rw Q a &&& rw Q b == 0) ||
        (rw R a &&& rw R b == 0) || (rw S a &&& rw S b == 0))) = true) :
    ∀ a b v0 v1 v2 v3 : Fin n, C.testBit a.val = true → C.testBit b.val = true →
      (rw P a.val).testBit v0.val = true → (rw P b.val).testBit v0.val = true →
      (rw Q a.val).testBit v1.val = true → (rw Q b.val).testBit v1.val = true →
      (rw R a.val).testBit v2.val = true → (rw R b.val).testBit v2.val = true →
      (rw S a.val).testBit v3.val = true → (rw S b.val).testBit v3.val = true → a = b := by
  intro a b v0 v1 v2 v3 ca cb pa pb qa qb ra rb sa sb
  have hc0 := chk_spec h a
  simp only [ca, Bool.not_true, Bool.false_or] at hc0
  have hc := allLT_spec hc0 b.val b.isLt
  have hP : (rw P a.val &&& rw P b.val == 0) = false := ne_zero_of_testBit (i := v0.val)
    (by rw [Nat.testBit_and, pa, pb]; rfl)
  have hQ : (rw Q a.val &&& rw Q b.val == 0) = false := ne_zero_of_testBit (i := v1.val)
    (by rw [Nat.testBit_and, qa, qb]; rfl)
  have hR : (rw R a.val &&& rw R b.val == 0) = false := ne_zero_of_testBit (i := v2.val)
    (by rw [Nat.testBit_and, ra, rb]; rfl)
  have hS : (rw S a.val &&& rw S b.val == 0) = false := ne_zero_of_testBit (i := v3.val)
    (by rw [Nat.testBit_and, sa, sb]; rfl)
  simp only [cb, hP, hQ, hR, hS, Bool.not_true, Bool.false_or, Bool.or_false, beq_iff_eq] at hc
  exact Fin.ext hc

end EpistemicCausal.Kit
