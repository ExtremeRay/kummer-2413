module

public import Kummer2413.MaximalOrder
import Kummer2413.Weighted
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Positive square roots in a maximal ordered extension

In the quadratic algebra with generator `u` satisfying `u² = a`, the constant
coefficient of `(x + y u)²` is `x² + a y²`. It is nonnegative when `a ≥ 0`,
so a sum of squares with nonnegative weights cannot equal `-1`.
-/

public section

open Polynomial

namespace Kummer.RealClosure

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {a : F}

private theorem re_square_nonneg (ha : 0 ≤ a) (z : QuadraticAlgebra F a 0) :
    0 ≤ (z ^ 2).re := by
  rw [sq, QuadraticAlgebra.re_mul, mul_assoc a]
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg ha (mul_self_nonneg _))

private theorem nonneg_weighted {E : Type u} [CommRing E] [Algebra F E]
    (ha : 0 ≤ a) (φ : E →ₐ[F] QuadraticAlgebra F a 0) {z : E} (hz : Weighted F E z) :
    0 ≤ (φ z).re := by
  induction hz with
  | sq b hb t =>
    rw [map_mul, map_pow, φ.commutes, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero]
    exact mul_nonneg hb (re_square_nonneg ha _)
  | add _ _ h₁ h₂ =>
    rw [map_add, QuadraticAlgebra.re_add]
    exact add_nonneg h₁ h₂

/-- Every nonnegative element has a square root in a maximal ordered extension. -/
theorem sqrt (h : MaxOrdered F) (ha : 0 ≤ a) : IsSquare a := by
  by_contra hn
  let f := X ^ 2 - C a
  have hf : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
      hn ⟨b, hb.symm.trans (sq b)⟩
  let u : QuadraticAlgebra F a 0 := ⟨0, 1⟩
  have hu : f.eval₂ (algebraMap F (QuadraticAlgebra F a 0)) u = 0 := by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, sq]
    apply QuadraticAlgebra.ext <;> simp [u]
  let φ : AdjoinRoot f →ₐ[F] QuadraticAlgebra F a 0 :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId F _) u hu
  have hP : -1 ∉ weightedCone F (AdjoinRoot f) := by
    intro hz
    have hneg := nonneg_weighted ha φ (z := -1) hz
    rw [map_neg, map_one, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hneg
    exact not_le.mpr neg_one_lt_zero hneg
  obtain ⟨b, hb⟩ := h f hf _ (weighted_preordering hP) (weighted_positive (AdjoinRoot f))
  have he : b ^ 2 = a := by simpa [f, IsRoot, sub_eq_zero] using hb
  exact hn ⟨b, he.symm.trans (sq b)⟩

end Kummer.RealClosure
