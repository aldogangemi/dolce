/-
  Data values for the Framester theories. Hand-written.

  OWL fixes the interpretation of datatypes, so they are definitions here, not vocabulary: the value
  spaces of `xsd:string`, the integer types and `xsd:boolean` are pairwise disjoint, and `xsd:int` is the
  32-bit range. `other` stands for the values of all remaining datatypes.
-/
namespace Framester

/-- A data value (the element of an RDF literal's value space). -/
inductive Literal where
  | str (s : String)
  | int (z : Int)
  | bool (b : Bool)
  | other (n : Nat)
deriving DecidableEq

/-- `rdfs:Literal`: every data value. -/
@[reducible] def rdfs_Literal (_ : Literal) : Prop := True

/-- `xsd:string`. -/
@[reducible] def xsd_string : Literal → Prop
  | .str _ => True
  | _ => False

/-- `xsd:int`: the integers from -2³¹ to 2³¹ - 1. -/
@[reducible] def xsd_int : Literal → Prop
  | .int z => -2147483648 ≤ z ∧ z ≤ 2147483647
  | _ => False

/-- `xsd:nonNegativeInteger`. -/
@[reducible] def xsd_nonNegativeInteger : Literal → Prop
  | .int z => 0 ≤ z
  | _ => False

/-- `xsd:boolean`. -/
@[reducible] def xsd_boolean : Literal → Prop
  | .bool _ => True
  | _ => False

end Framester
