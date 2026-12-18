module
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial
namespace Kummer
universe u

namespace RealClosure
variable (F E : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [CommRing E] [Algebra F E]

/-- Sums of squares with nonnegative weights in the base field. -/
inductive Weighted : E → Prop
  | sq (a : F) (ha : 0 ≤ a) (x : E) : Weighted (algebraMap F E a * x ^ 2)
  | add {x y : E} (hx : Weighted x) (hy : Weighted y) : Weighted (x+y)

variable {F E}

private theorem Weighted.mul_sq {x : E} (hx : Weighted F E x)
    (a : F) (ha : 0 ≤ a) (y : E) : Weighted F E (x * (algebraMap F E a * y ^ 2)) := by
  induction hx with
  | sq b hb t =>
    convert Weighted.sq (F := F) (E := E) (b*a) (mul_nonneg hb ha) (t*y) using 1
    rw [map_mul, mul_pow]; ring
  | add _ _ h₁ h₂ =>
    rw [add_mul]
    exact .add h₁ h₂

/-- The subsemiring of weighted sums of squares. -/
def weightedCone (F E : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [CommRing E] [Algebra F E] : Subsemiring E where
  carrier := {x | Weighted F E x}
  zero_mem' := by simpa using Weighted.sq (F := F) (E := E) 0 le_rfl 1
  one_mem' := by simpa using Weighted.sq (F := F) (E := E) 1 zero_le_one 1
  add_mem' := Weighted.add
  mul_mem' {x y} hx hy := by
    change Weighted F E x at hx
    change Weighted F E y at hy
    change Weighted F E (x*y)
    induction hy with
    | sq b hb t => exact hx.mul_sq b hb t
    | add _ _ h₁ h₂ =>
      rw [mul_add]
      exact .add h₁ h₂

theorem weighted_preordering (h : -1 ∉ weightedCone F E) : (weightedCone F E).IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨x, rfl⟩
    change Weighted F E _
    simpa [sq] using Weighted.sq (F := F) (E := E) 1 zero_le_one x
  neg_one_notMem := h

theorem weighted_positive (E : Type u) [CommRing E] [Algebra F E] (a : F) (ha : 0 ≤ a) :
    algebraMap F E a ∈ weightedCone F E := by
  change Weighted F E _
  simpa using Weighted.sq (F := F) (E := E) a ha 1

end RealClosure
end Kummer
