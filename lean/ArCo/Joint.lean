/-
  ArCo Core 2.0 with the alignment to DUL 4.7.1 and d0 1.8, in two versions: as published, and with the
  proposed fixes of `../arco/core-fixes.patch`. Hand-written.
-/
import ArCo.Published.Axioms
import ArCo.Proposed.Axioms
import ArCo.Align.Axioms

namespace ArCo.Published
/-- ArCo Core 2.0 as published, aligned to DUL and d0. -/
class Aligned (E : Type u) extends ArCo.Align.TheoryAl E, ArCo.Published.TheoryPb E
/-- The same with DUL's HasKey axioms, read first-order. -/
class AlignedWithKeys (E : Type u) extends Aligned E, DUL.D0.TheoryWithKeysD0 E Framester.Literal
end ArCo.Published

namespace ArCo.Proposed
/-- ArCo Core 2.0 with the proposed fixes, aligned to DUL and d0. -/
class Aligned (E : Type u) extends ArCo.Align.TheoryAl E, ArCo.Proposed.TheoryFx E
/-- The same with DUL's HasKey axioms, read first-order. -/
class AlignedWithKeys (E : Type u) extends Aligned E, DUL.D0.TheoryWithKeysD0 E Framester.Literal
end ArCo.Proposed
