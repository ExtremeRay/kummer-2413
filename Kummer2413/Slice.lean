module

public import Kummer2413.CurvePrime
public import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# Local curves retaining a prescribed parameter

In the argument of Theorem 2.4.13, the target parameter `a` will have nonzero
cotangent class but zero pullback in the source cotangent space. We retain this
parameter and kill the remaining generators of the target maximal ideal.
This combines the local choices of curves in Proposition 2.3.6 and Lemma 2.3.7.
-/

public section

open IsLocalRing

namespace Kummer

variable {A B : Type*} [CommRing A] [CommRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]

/-- In a Noetherian local ring, a parameter with nonzero cotangent class
can replace one member of a minimal generating set of the maximal ideal. -/
theorem exists_complementary_ideal (a : A) (ha : a ∈ maximalIdeal A)
    (ha2 : a ∉ maximalIdeal A ^ 2) :
    ∃ I : Ideal A, I.spanFinrank < (maximalIdeal A).spanFinrank ∧
      maximalIdeal A = Ideal.span {a} ⊔ I := by
  classical
  have hfg := IsNoetherian.noetherian (maximalIdeal A)
  let s := hfg.finite_generators.toFinset
  have hs : Ideal.span (s : Set A) = maximalIdeal A := by
    rw [show (s : Set A) = _ from hfg.finite_generators.coe_toFinset]
    exact Submodule.span_generators _
  have hsub := Ideal.span_le.mp hs.le
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp
    (show a ∈ Submodule.span A (s : Set A) from hs.ge ha)
  -- Some coefficient must be a unit, since otherwise the sum belongs to m².
  obtain ⟨x, hx, hxunit⟩ : ∃ x ∈ s, IsUnit (c x) := by
    by_contra! h
    apply ha2
    rw [← hc, pow_two]
    exact Ideal.sum_mem _ fun y hy ↦ Ideal.mul_mem_mul (h y hy) (hsub hy)
  let I := Ideal.span ((s.erase x : Finset A) : Set A)
  have hI : I ≤ maximalIdeal A :=
    Ideal.span_le.mpr fun _ hy ↦ hsub (Finset.mem_of_mem_erase hy)
  refine ⟨I, ?_, le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha) hI)⟩
  · have hcard : s.card = (maximalIdeal A).spanFinrank := by
      rw [← Set.ncard_coe_finset, show (s : Set A) = _ from hfg.finite_generators.coe_toFinset]
      exact hfg.generators_ncard
    refine lt_of_le_of_lt (Submodule.spanFinrank_span_le_ncard_of_finite
      (s.erase x).finite_toSet) ?_
    rw [Set.ncard_coe_finset, ← hcard]
    exact Finset.card_erase_lt_of_mem hx
  · apply hs.ge.trans
    refine Ideal.span_le.mpr fun y hy ↦ ?_
    by_cases h : y = x
    · subst y
      apply (Ideal.unit_mul_mem_iff_mem _ hxunit).mp
      have hsum : ∑ y ∈ s.erase x, c y • y ∈ I :=
        Ideal.sum_mem _ fun y hy ↦ I.smul_mem (c y) (Ideal.subset_span hy)
      have hcx : c x * x = a - ∑ y ∈ s.erase x, c y • y :=
        eq_sub_iff_add_eq.mpr ((s.add_sum_erase (fun y ↦ c y • y) hx).trans hc)
      rw [hcx]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
        (Submodule.mem_sup_right hsum)
    · exact Submodule.mem_sup_right (Ideal.subset_span (Finset.mem_erase.mpr ⟨h, hy⟩))

/-- A local quasi-finite map admits a one-dimensional prime slice on which
the chosen target parameter generates the maximal ideal modulo the contraction.
The contraction is nonmaximal by incomparability of primes. -/
theorem exists_curve_slice (φ : A →+* B) [IsLocalHom φ] (hφ : φ.QuasiFinite)
    (hd : (maximalIdeal A).spanFinrank ≤ ringKrullDim B)
    (a : A) (ha : a ∈ maximalIdeal A) (ha2 : a ∉ maximalIdeal A ^ 2) :
    ∃ Q : Ideal B, Q.IsPrime ∧ ringKrullDim (B ⧸ Q) = 1 ∧
      maximalIdeal A = Ideal.span {a} ⊔ Q.comap φ ∧ Q.comap φ ≠ maximalIdeal A := by
  obtain ⟨I, hI, hgen⟩ := exists_complementary_ideal a ha ha2
  have hIm : I ≤ maximalIdeal A := hgen ▸ le_sup_right
  obtain ⟨Q, hQ, hIQ, hdim⟩ := exists_curve_prime_over φ I hIm
    ((Nat.cast_lt.mpr hI).trans_le hd)
  have hQm := le_maximalIdeal_of_isPrime Q
  have hcon : Q.comap φ ≤ maximalIdeal A :=
    (Ideal.comap_mono hQm).trans (maximalIdeal_comap φ).le
  refine ⟨Q, hQ, hdim, le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha) hcon), ?_⟩
  · exact hgen.le.trans (sup_le_sup_left (Ideal.map_le_iff_le_comap.mp hIQ) _)
  · intro heq
    let := φ.toAlgebra
    have : Algebra.QuasiFinite A B := hφ
    have hmax := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) Q (maximalIdeal B)
      hQm (heq.trans (maximalIdeal_comap φ).symm)
    have hzero := dim_quotient_eq_coheight (⊤ : PrimeSpectrum B)
    rw [PrimeSpectrum.asIdeal_top, ← hmax, hdim, Order.coheight_top, WithBot.coe_zero] at hzero
    exact one_ne_zero hzero

end Kummer
