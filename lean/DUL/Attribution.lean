/-
  The Attribution pattern (DUL 4.4 + Attribution, Dec 2026): a consequence of its key.
-/

import DUL.Axioms

namespace DUL.Attribution

universe u v
variable {E : Type u} {L : Type v} [DUL.Keys E L]

open DUL DUL.Signature

/-- `HasKey(Attribution () (includesEntity includesAttribute includesTime))` collapses more than
intended: since `includesTime ⊑ includesEntity`, the time itself serves as the shared
`includesEntity` value. So two attributions of the same attribute at the same time are the same
situation, whatever entities they are about: "x is red at t" and "y is red at t" coincide. (The
same holds with the attribute as the shared value, since `includesAttribute ⊑ includesEntity`.)
In OWL the key applies to named individuals only, which is exactly where data is asserted. -/
theorem attribution_key_collapse (a b r t : E) (ha : Attribution (L := L) a) (hb : Attribution (L := L) b)
    (har : includesAttribute (L := L) a r) (hbr : includesAttribute (L := L) b r)
    (hat : includesTime (L := L) a t) (hbt : includesTime (L := L) b t)
    (hsub : ∀ x y : E, includesTime (L := L) x y → includesEntity (L := L) x y) : a = b :=
  Keys.Attribution_key a b t r t ha hb (hsub a t hat) (hsub b t hbt) har hbr hat hbt

end DUL.Attribution
