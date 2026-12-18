module

public import Kummer2413.LocalCurves
public import Kummer2413.Slice
public import Kummer2413.Ramification
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The local argument for Theorem 2.4.13

This file uses a local dimension inequality and the one-dimensional input as
explicit hypotheses. It makes no irreducibility assumption on either variety.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Kummer

universe u

/-- A nonzero cotangent class remains nonzero after pullback. The target parameter
is retained on a regular one-dimensional quotient and the source is cut down by
Krull's height theorem. -/
theorem parameter_survives
    {A B R : Type u} [CommRing A] [CommRing B] [Field R]
    [IsRegularLocalRing A] [IsNoetherianRing B] [IsLocalRing B]
    (hdvr : DVRNonramification R) (ev : A →+* R) [IsLocalHom ev]
    (φ : A →+* B) [IsLocalHom φ] (hq : φ.QuasiFinite) (hr : RingRealFibered φ)
    (hd : ringKrullDim A ≤ ringKrullDim B)
    (a : A) (ha : a ∈ maximalIdeal A) (ha2 : a ∉ maximalIdeal A ^ 2) :
    φ a ∉ maximalIdeal B ^ 2 := by
  obtain ⟨Q, hQ, hdim, hgen, hne⟩ := exists_curve_slice φ hq
    (by rw [IsRegularLocalRing.spanFinrank_maximalIdeal]; exact hd) a ha ha2
  exact not_mem_sq_of_slice φ hdvr ev hq hr a Q hdim hgen hne

variable {R : Type u} [Field R] {X Y : Scheme.{u}}
  {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)} {x : Spec (.of R) ⟶ X}

/-- Local form of the theorem, conditional only on the indicated DVR result.
Quasi-finiteness supplies the reverse dimension inequality. -/
theorem tangentMap_bijective_local
    (hdvr : DVRNonramification R)
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hx : x ≫ pX = 𝟙 _)
    (hr : RealFibered f) (hsx : SmoothPoint x) (hsy : SmoothPoint (x ≫ f))
    (hq : f.QuasiFiniteAt (x (closedPoint R)))
    (hd : ringKrullDim (Y.presheaf.stalk (f (x (closedPoint R)))) ≤
      ringKrullDim (X.presheaf.stalk (x (closedPoint R)))) :
    Function.Bijective (tangentMap (x := x) f hf rfl) := by
  have hy : (x ≫ f) ≫ pY = 𝟙 _ := by rw [Category.assoc, hf, hx]
  have hxreg : IsRegularLocalRing (X.presheaf.stalk (x (closedPoint R))) := hsx
  have hyreg : IsRegularLocalRing (Y.presheaf.stalk (f (x (closedPoint R)))) := hsy
  have hyreg' : IsRegularLocalRing (Y.presheaf.stalk ((x ≫ f) (closedPoint R))) := hsy
  let φ := (f.stalkMap (x (closedPoint R))).hom
  have : IsLocalHom φ := inferInstanceAs (IsLocalHom (f.stalkMap (x (closedPoint R))).hom)
  have surj : Function.Surjective (tangentMap (x := x) f hf rfl) := by
    by_contra hn
    obtain ⟨a, ha, ha2, hzero⟩ := exists_ramified_of_not_surjective f hf hx hn
    have hev : IsLocalHom (Scheme.stalkClosedPointTo (x ≫ f)).hom := inferInstance
    exact @parameter_survives _ _ R _ _ _ hyreg _ _ hdvr (Scheme.stalkClosedPointTo (x ≫ f)).hom hev φ ‹IsLocalHom φ›
      hq (hr.stalk _) hd a ha ha2 hzero
  have := Tangent.finite hx
  have := Tangent.finite hy
  have heq : Module.finrank R (Tangent pX x) = Module.finrank R (Tangent pY (x ≫ f)) := by
    apply (Nat.cast_injective (R := WithBot ℕ∞))
    rw [Tangent.finrank_eq_ringKrullDim hx, Tangent.finrank_eq_ringKrullDim hy]
    exact le_antisymm (ringKrullDim_le_of_quasiFinite φ hq) hd
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr surj, surj⟩

end Kummer
