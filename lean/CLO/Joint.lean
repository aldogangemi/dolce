/-
  The Core Legal Ontology with both extensions, together with DUL 4.7.1 and d0 1.8. Hand-written.
-/
import CLO.Positions.Axioms
import CLO.Ili.Axioms
import DUL.D0.Axioms

namespace CLO
universe u v

/-- CLO 8.7, Normative Positions 8.2 and Legal ILI 8.3, over DUL 4.7.1 and d0 1.8. -/
class TheoryClo (E : Type u) (L : outParam (Type v)) extends
    CLO.Positions.TheoryNp E L, CLO.Ili.TheoryLi E L, DUL.D0.TheoryD0 E L

/-- The same with DUL's HasKey axioms, read first-order. -/
class TheoryWithKeysClo (E : Type u) (L : outParam (Type v)) extends CLO.TheoryClo E L, DUL.D0.TheoryWithKeysD0 E L

end CLO
