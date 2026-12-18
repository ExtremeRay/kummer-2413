module

public import Kummer2413.LocalCurves
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Reduction of the curve argument to a statement on valued field extensions

We pass from a possibly singular one-dimensional local domain to a valuation
ring of its fraction field dominating that domain. A local homomorphism sends the
square of the maximal ideal into the square of the maximal ideal, so it suffices
to exclude ramification in the dominating valuation ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Kummer

universe u

variable {V W K L R : Type u} [CommRing V] [CommRing W]
  [Field K] [Field L] [Field R]

/-- The valuation-theoretic input from Lemma 2.1.16. For a finite real fibered
field extension `K → L`, a discrete valuation on `K` whose residue field embeds
in `R` has the same value group as any extension to `L`. The local map `j`
and the compatibility condition express that `D` dominates `V` over `K → L`. -/
def ValueGroupUnchanged (R : Type u) [Field R] : Prop :=
  ∀ {V K L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field L] [Algebra V K] [IsFractionRing V K] [Algebra K L]
    [FiniteDimensional K L], (ResidueField V →+* R) →
    RingRealFibered (algebraMap K L) →
    ∀ (D : ValuationSubring L) (j : V →+* D) [IsLocalHom j],
      (∀ a, (j a : L) = algebraMap K L (algebraMap V K a)) →
      ∀ x : L, ∃ y : K, D.valuation x = D.valuation (algebraMap K L y)

section FractionFields

variable [Algebra V K] [Algebra W L] [IsFractionRing W L]
  {ψ : V →+* W} (ι : K →+* L)
  (he : ι.comp (algebraMap V K) = (algebraMap W L).comp ψ)

include he in
/-- Real fiberedness passes to the extension of fraction fields, as in Corollary 2.1.12. -/
theorem RingRealFibered.fraction (hr : RingRealFibered ψ) : RingRealFibered ι := by
  have := IsPreimmersion.of_isLocalization (R := W) (S := L) (nonZeroDivisors W)
  apply RealFibered.of_comp (j := Spec.map (CommRingCat.ofHom (algebraMap V K)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he, CommRingCat.ofHom_comp, Spec.map_comp]
  exact hr.precomp _

include he in
/-- A quasi-finite inclusion of domains induces a finite extension of fraction fields. -/
theorem finite_fraction_of_quasiFinite (hq : ψ.QuasiFinite) : ι.Finite := by
  have hι : ι.QuasiFinite := by
    apply RingHom.QuasiFinite.of_comp (g := algebraMap V K)
    rw [he]
    exact (RingHom.quasiFinite_algebraMap.mpr inferInstance).comp hq
  let := ι.toAlgebra
  exact Algebra.QuasiFinite.iff_of_isArtinianRing.mp hι

end FractionFields

section Values

variable [IsDomain V] [IsDiscreteValuationRing V] [Algebra V K] [IsFractionRing V K]
  (ι : K →+* L) (D : ValuationSubring L) (j : V →+* D)
  (hj : ∀ a, (j a : L) = ι (algebraMap V K a))

include hj in
/-- A field element of strictly positive additive valuation lies in the base
valuation ring. Indeed, otherwise its inverse would lie there. -/
private theorem integer_of_value_lt_one (y : K) (hy : D.valuation (ι y) < 1) :
    IsLocalization.IsInteger V y := by
  by_cases h : y = 0
  · exact ⟨0, (map_zero _).trans h.symm⟩
  rcases ValuationRing.isInteger_or_isInteger V y with hmem | ⟨a, ha⟩
  · exact hmem
  apply False.elim
  apply hy.not_ge
  apply (D.valuation.one_le_val_iff ((map_ne_zero_iff ι ι.injective).mpr h)).mpr
  rw [← map_inv₀, ← ha, ← hj]
  exact D.valuation_le_one _

include hj in
/-- When the value group is unchanged, every nonunit of the dominating ring is
a unit times a nonunit of the base. Thus the original uniformizer generates
the maximal ideal of the dominating ring. -/
theorem maximalIdeal_le_of_values
    (hval : ∀ x : L, ∃ y : K, D.valuation x = D.valuation (ι y))
    (t : V) (ht : maximalIdeal V = Ideal.span {t}) :
    maximalIdeal D ≤ Ideal.span {j t} := by
  intro x hx
  obtain ⟨y, hy⟩ := hval x
  have hlt : D.valuation (ι y) < 1 := hy ▸ (D.valuation_lt_one_iff x).mp hx
  obtain ⟨a, rfl⟩ := integer_of_value_lt_one ι D j hj y hlt
  rw [← hj] at hy hlt
  have ha : a ∈ maximalIdeal V := by
    intro hu
    exact hlt.ne ((D.valuation_eq_one_iff (j a)).mp (hu.map j))
  rw [ht, Ideal.mem_span_singleton] at ha
  obtain ⟨u, hu⟩ := (D.valuation_eq_iff _ _).mp hy
  have hxu : (u : D) * j a = x := Subtype.ext hu
  rw [← hxu, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_right (map_dvd j ha) _

end Values

/-- A uniformizer of the base DVR generates the maximal ideal of every
valuation ring dominating it in a finite real fibered extension. -/
def UniformizerGenerates (R : Type u) [Field R] : Prop :=
  ∀ {V K L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field L] [Algebra V K] [IsFractionRing V K] [Algebra K L]
    [FiniteDimensional K L], (ResidueField V →+* R) →
    RingRealFibered (algebraMap K L) →
    ∀ (D : ValuationSubring L) (j : V →+* D) [IsLocalHom j],
      (∀ a, (j a : L) = algebraMap K L (algebraMap V K a)) →
      ∀ t : V, maximalIdeal V = Ideal.span {t} → maximalIdeal D ≤ Ideal.span {j t}

/-- The ramification statement for fields rules out a vanishing differential
on the original, possibly singular, one-dimensional local domain. -/
theorem dvrNonramification_of_uniformizerGenerates (h : UniformizerGenerates R) :
    DVRNonramification R := by
  intro V W _ _ _ _ _ _ _ _ ev ψ _ hi hq hr t ht hsq
  let K := FractionRing V
  let L := FractionRing W
  let ι : K →+* L := IsFractionRing.lift
    (g := (algebraMap W L).comp ψ) ((IsFractionRing.injective W L).comp hi)
  have he : ι.comp (algebraMap V K) = (algebraMap W L).comp ψ :=
    RingHom.ext fun a ↦ IsFractionRing.lift_algebraMap (K := K)
      (g := (algebraMap W L).comp ψ) ((IsFractionRing.injective W L).comp hi) a
  let := ι.toAlgebra
  have : FiniteDimensional K L := finite_fraction_of_quasiFinite ι he hq
  obtain ⟨D, hD, hlocal⟩ := exists_factor_valuationRing (algebraMap W L)
  let k : W →+* D := (algebraMap W L).codRestrict D.toSubring hD
  let j := k.comp ψ
  have hj : ∀ a, (j a : L) = ι (algebraMap V K a) :=
    fun a ↦ (RingHom.congr_fun he a).symm
  have hm := h (V := V) (K := K) (L := L) ev (hr.fraction ι he) D j hj t ht
  have hs : j t ∈ Ideal.span {j t} ^ 2 := by
    apply Ideal.pow_right_mono hm
    apply Ideal.pow_right_mono (map_maximalIdeal_le k)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem k hsq
  have htn : j t ≠ 0 := by
    intro hzero
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht |>.ne_zero
    apply hi
    apply IsFractionRing.injective W L
    rw [map_zero, map_zero]
    exact congrArg (fun z : D ↦ (z : L)) hzero
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at hs
  obtain ⟨b, hb⟩ := hs
  have hu : IsUnit (j t) := IsUnit.of_mul_eq_one b
    (mul_left_cancel₀ htn (by rw [← mul_assoc, ← hb, mul_one]))
  exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht).not_isUnit
    ((isUnit_map_iff j t).mp hu)

/-- The value-group condition implies nonramification, including on singular curves. -/
theorem dvrNonramification_of_valueGroupUnchanged (h : ValueGroupUnchanged R) :
    DVRNonramification R := by
  apply dvrNonramification_of_uniformizerGenerates
  intro V K L _ _ _ _ _ _ _ _ _ ev hr D j _ hj t ht
  exact maximalIdeal_le_of_values (algebraMap K L) D j hj
    (h (K := K) ev hr D j hj) t ht

end Kummer
