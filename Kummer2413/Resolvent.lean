module

public import Kummer2413.DVR

/-!
# A test for ramification using a rational function

If a uniformizer decomposes as a product of two nonunits `x y` in a valuation
ring, the expression `x/(t + x²)` is the reciprocal of the nonunit `x + y`.
Integrality of this expression, with nonzero denominator, rules out such a
factorization. This gives another route to the conclusion of Lemma 2.1.16.
-/

@[expose] public section

open IsLocalRing

namespace Kummer

universe u

/-- In a finite real fibered extension `L/K`, for a DVR `V` of `K` whose residue
field embeds in `R`, consider the rational function `x ↦ x/(t + x²)` attached
to a uniformizer `t`. It has no poles on `L` and takes integral values over `V`. -/
def IntegralResolvent (R : Type u) [Field R] : Prop :=
  ∀ {V K L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field L] [Algebra V K] [IsFractionRing V K] [Algebra K L]
    [Algebra V L] [IsScalarTower V K L] [FiniteDimensional K L],
    (ResidueField V →+* R) → RingRealFibered (algebraMap K L) →
    ∀ t : V, maximalIdeal V = Ideal.span {t} → ∀ x : L,
      algebraMap V L t + x ^ 2 ≠ 0 ∧ IsIntegral V (x / (algebraMap V L t + x ^ 2))

private theorem divides_of_resolvent {V L : Type u} [CommRing V] [Field L]
    [Algebra V L] (D : ValuationSubring L) (j : V →+* D)
    (hj : ∀ a, (j a : L) = algebraMap V L a) (t : V)
    (h : ∀ x : L, algebraMap V L t + x ^ 2 ≠ 0 ∧
      IsIntegral V (x / (algebraMap V L t + x ^ 2))) :
    maximalIdeal D ≤ Ideal.span {j t} := by
  let := j.toAlgebra
  have : IsScalarTower V D L := IsScalarTower.of_algebraMap_eq fun a ↦ (hj a).symm
  intro x hx
  rw [Ideal.mem_span_singleton]
  rcases ValuationRing.dvd_total (j t) x with hdiv | ⟨y, hy⟩
  · exact hdiv
  obtain ⟨hne, hint⟩ := h x
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.tower_top (A := D))
  have hu : IsUnit (y + x) := by
    apply IsUnit.of_mul_eq_one a
    apply IsFractionRing.injective D L
    rw [map_mul, map_one, ha, map_add]
    change ((y : L) + (x : L)) * ((x : L) / _) = 1
    rw [← mul_div_assoc, div_eq_iff hne, one_mul, ← hj, hy]
    change ((y : L) + x) * x = (x : L) * y + x ^ 2
    rw [add_mul, mul_comm (y : L), pow_two]
  have huy : IsUnit y := (isUnit_or_isUnit_of_isUnit_add hu).resolve_right hx
  rw [hy]
  simpa using mul_dvd_mul_left x (huy.dvd : y ∣ 1)

/-- The integrality test rules out ramification even on singular source curves. -/
theorem dvrNonramification_of_integralResolvent {R : Type u} [Field R]
    (h : IntegralResolvent R) : DVRNonramification R := by
  apply dvrNonramification_of_uniformizerGenerates
  intro V K L _ _ _ _ _ _ _ _ _ ev hr D j _ hj t ht
  let := Algebra.compHom L (algebraMap V K)
  have : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact divides_of_resolvent D j hj t (h (K := K) (L := L) ev hr t ht)

end Kummer
