module

public import Kummer2413.IntegralBound
public import Kummer2413.RealImage
public import Kummer2413.Resolvent
public import Kummer2413.Signs
public import Kummer2413.TraceBounds

/-!
# Excluding ramification by bounding a trace

For a uniformizer t, put z = x/(t + x²) and q = Tr(z²).
Every ordering makes q nonnegative. When t is positive, t*q is bounded
by the extension degree. The two signs of t then force q to belong to the
valuation ring. Each conjugate of z has square at most q in the positive
ordering, so z is integral. This replaces the counting of orderings in
the proof of Lemma 2.1.16.
-/

public section

open Algebra IsLocalRing

namespace Kummer

universe u

variable {V K L R : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Field L] [Field R] [Algebra V K] [IsFractionRing V K] [Algebra K L]
  [Algebra V L] [IsScalarTower V K L] [FiniteDimensional K L]

variable (hext : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    ∃ (S : Type u) (_ : Field S) (_ : LinearOrder S) (_ : IsStrictOrderedRing S)
      (_ : IsRealClosed S) (ι : F →+* S), StrictMono ι)

include hext in
private theorem trace_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (hr : RingRealFibered (algebraMap K L)) (z : L) : 0 ≤ trace K L (z ^ 2) := by
  obtain ⟨S, _, _, _, _, ι, hι⟩ := hext K
  let := ι.toAlgebra
  have hm : StrictMono (algebraMap K S) := hι
  exact (trace_square_bounds hm z (fun σ ↦ realFibered_image (S := S) hr σ z)).1

include hext in
private theorem trace_bounded [LinearOrder K] [IsStrictOrderedRing K]
    (hr : RingRealFibered (algebraMap K L)) (t : K) (ht : 0 < t) (x : L) :
    algebraMap K L t + x ^ 2 ≠ 0 ∧
      ∃ n : ℕ, t * trace K L ((x / (algebraMap K L t + x ^ 2)) ^ 2) ≤ n := by
  obtain ⟨S, _, _, _, _, ι, hι⟩ := hext K
  let := ι.toAlgebra
  have hm : StrictMono (algebraMap K S) := hι
  exact trace_resolvent_bounds hm t ht x (fun σ ↦ realFibered_image (S := S) hr σ x)

include hext in
theorem integralResolvent_of_extension (R : Type u) [Field R] [IsRealClosed R]
    : IntegralResolvent R := by
  intro V K L _ _ _ _ _ _ _ _ _ _ _ e hr t ht x
  obtain ⟨_, _⟩ := order_of_realClosed R
  have ht' := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  let a := algebraMap V K t
  let z := x / (algebraMap K L a + x ^ 2)
  let q := trace K L (z ^ 2)
  have hq : IsLocalization.IsInteger V q := by
    apply isInteger_of_nonneg_and_bound e ht'
    · intro _ _
      exact trace_nonneg hext hr z
    · intro _ _ hp
      exact (trace_bounded hext hr a hp x).2
  obtain ⟨_, _, hp, hcv⟩ := exists_order_of_uniformizer (K := K) e ht'
  rw [IsScalarTower.algebraMap_apply V K L]
  refine ⟨(trace_bounded hext hr a hp x).1, ?_⟩
  obtain ⟨S, _, _, _, _, ι, hι⟩ := hext K
  let := ι.toAlgebra
  have hm : StrictMono (algebraMap K S) := hι
  exact integral_of_bounded_conjugates hm hcv z q hq
    (trace_square_bounds hm z (fun σ ↦ realFibered_image (S := S) hr σ z)).2

end Kummer
