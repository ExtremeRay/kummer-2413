module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Extension
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Integrality from a bound on all conjugates

Suppose the image of `V` in the ordered field `K` is convex. In an ordered
extension `S` take the subring of elements bounded in absolute value by some
element of `V`. If all conjugates of `z` lie in this subring, then the
coefficients of the monic minimal polynomial of `z` do too. As these
coefficients belong to `K`, convexity places them in `V`.
-/

public section

open IsLocalization Polynomial

namespace Kummer

universe u

private def boundedSubring (V K S : Type u) [CommRing V] [Field K] [Field S]
    [LinearOrder S] [IsStrictOrderedRing S] [Algebra V K] [Algebra K S] : Subring S where
  carrier := {x | ∃ b : K, IsInteger V b ∧ |x| ≤ algebraMap K S b}
  zero_mem' := ⟨0, isInteger_zero, by simp⟩
  one_mem' := ⟨1, isInteger_one, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + b, isInteger_add ha hb, ?_⟩
    rw [map_add]
    exact (abs_add_le x y).trans (add_le_add hx hy)
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, isInteger_mul ha hb, ?_⟩
    rw [abs_mul, map_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rwa [abs_neg]⟩

private theorem mem_boundedSubring_of_sq_le {V K S : Type u} [CommRing V] [Field K] [Field S]
    [LinearOrder S] [IsStrictOrderedRing S] [Algebra V K] [Algebra K S] {q : K}
    (hq : IsInteger V q) {x : S} (hx : x ^ 2 ≤ algebraMap K S q) :
    x ∈ boundedSubring V K S := by
  rcases le_total |x| 1 with h | h
  · exact ⟨1, isInteger_one, by rwa [map_one]⟩
  · exact ⟨q, hq, (le_self_pow₀ h (by decide : (2 : ℕ) ≠ 0)).trans
      ((sq_abs x).le.trans hx)⟩

private theorem integer_of_bounded {V K S : Type u} [CommRing V] [Field K] [Field S]
    [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder S] [IsStrictOrderedRing S]
    [Algebra V K] [Algebra K S]
    (hord : StrictMono (algebraMap K S))
    (hcv : ∀ a b : K, 0 ≤ a → a ≤ b → IsInteger V b → IsInteger V a)
    {x : K} (hx : algebraMap K S x ∈ boundedSubring V K S) : IsInteger V x := by
  obtain ⟨b, hb, h⟩ := hx
  rcases le_total 0 x with h0 | h0
  · exact hcv x b h0 (hord.le_iff_le.mp ((le_abs_self _).trans h)) hb
  · have hneg : -x ≤ b := by
      apply hord.le_iff_le.mp
      rw [map_neg]
      exact (neg_le_abs _).trans h
    obtain ⟨a, ha⟩ := hcv (-x) b (neg_nonneg.mpr h0) hneg hb
    exact ⟨-a, by rw [map_neg, ha, neg_neg]⟩

/-- A bound on the squares of all conjugates in an ordered extension implies
integrality over a convex subring. In particular this applies to a DVR in `K`. -/
theorem integral_of_bounded_conjugates {V K L S : Type u} [CommRing V]
    [Field K] [Field L] [Field S] [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder S] [IsStrictOrderedRing S] [Algebra V K] [Algebra K L] [Algebra V L]
    [IsScalarTower V K L] [FiniteDimensional K L] [Algebra K S]
    (hord : StrictMono (algebraMap K S))
    (hcv : ∀ a b : K, 0 ≤ a → a ≤ b → IsInteger V b → IsInteger V a)
    (z : L) (q : K) (hq : IsInteger V q)
    (hb : ∀ σ : L →ₐ[K] AlgebraicClosure S, ∃ s : S,
      algebraMap S (AlgebraicClosure S) s = σ z ∧ s ^ 2 ≤ algebraMap K S q) :
    IsIntegral V z := by
  let E := AlgebraicClosure S
  let C := boundedSubring V K S
  let i := (algebraMap S E).comp C.subtype
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) z)
  have hroot : ∀ a ∈ ((minpoly K z).map (algebraMap K E)).roots, a ∈ i.range := by
    intro a ha
    have hmem : a ∈ (minpoly K z).rootSet E := by
      rw [mem_rootSet', ← eval_map_algebraMap, ← IsRoot.def, ← mem_roots']
      exact ha
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits E
      (fun _ ↦ IsAlgClosed.splits _)] at hmem
    obtain ⟨σ, rfl⟩ := hmem
    obtain ⟨s, hs, hs'⟩ := hb σ
    exact ⟨⟨s, mem_boundedSubring_of_sq_le hq hs'⟩, hs⟩
  have hl : (minpoly K z).map (algebraMap K E) ∈ lifts i :=
    (IsAlgClosed.splits _).mem_lift_of_roots_mem_range (hm.map _) i hroot
  have hv : minpoly K z ∈ lifts (algebraMap V K) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨s, hs⟩ := hl n
    rw [coeff_map, IsScalarTower.algebraMap_apply K S E] at hs
    have he : (s : S) = algebraMap K S ((minpoly K z).coeff n) :=
      (algebraMap S E).injective hs
    apply integer_of_bounded hord hcv
    rw [← he]
    exact s.property
  obtain ⟨p, hp, _, hmon⟩ := lifts_and_degree_eq_and_monic hv hm
  refine ⟨p, hmon, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap K, hp, minpoly.aeval]

end Kummer
