/-
  The Core Legal Ontology with both extensions, together with DUL 4.6 and d0 1.7. Hand-written.
-/
import CLO.Positions.Axioms
import CLO.Ili.Axioms
import DUL.D0.Axioms

namespace CLO
universe u v

/-- CLO 8.6, Normative Positions 8.1 and Legal ILI 8.2, over DUL 4.6 and d0 1.7. -/
class TheoryClo (E : Type u) (L : outParam (Type v)) extends
    CLO.Positions.TheoryNp E L, CLO.Ili.TheoryLi E L, DUL.D0.TheoryD0 E L

/-- The same with DUL's HasKey axioms, read first-order. -/
class TheoryWithKeysClo (E : Type u) (L : outParam (Type v)) extends CLO.TheoryClo E L, DUL.D0.TheoryWithKeysD0 E L

end CLO
