module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Local dimension bounds

A quasi-finite map contracts no strict chain of primes in the local ring.
We also compare the fiber at a rational point with a base change along its section.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace Kummer

universe u

/-- Incomparability for a quasi-finite algebra gives an upper bound on its dimension. -/
theorem ringKrullDim_le_of_quasiFinite {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.QuasiFinite) : ringKrullDim B ≤ ringKrullDim A := by
  let := φ.toAlgebra
  have : Algebra.QuasiFinite A B := hφ
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ)
  intro P Q h
  refine lt_of_le_of_ne (Ideal.comap_mono (show P.asIdeal ≤ Q.asIdeal from h.le)) ?_
  intro e
  apply h.ne
  exact PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq
    (R := A) P.asIdeal Q.asIdeal h.le (congrArg PrimeSpectrum.asIdeal e))

variable {R : Type u} [Field R] {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- The pullback along a rational point of a separated scheme has as underlying space
the set-theoretic fiber with the subspace topology. -/
noncomputable def rationalFiberHomeo (f : X ⟶ Y)
    (p : Y ⟶ Spec (.of R)) [IsSeparated p]
    (y : Spec (.of R) ⟶ Y) (hy : y ≫ p = 𝟙 _) :
    ↑(pullback f y) ≃ₜ (f ⁻¹' {y (closedPoint R)}) := by
  haveI : IsClosedImmersion (y ≫ p) := hy.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  haveI := IsClosedImmersion.of_comp y p
  refine (pullback.fst f y).isEmbedding.toHomeomorph.trans (.setCongr ?_)
  rw [Scheme.Pullback.range_fst]
  congr 1
  exact Set.range_eq_singleton fun t ↦ congrArg y (Subsingleton.elim t (closedPoint R))

/-- A discrete rational fiber implies quasi-finiteness at every point of that fiber. -/
theorem quasiFiniteAt_of_discrete_pullback
    (f : X ⟶ Y) [LocallyOfFiniteType f] (p : Y ⟶ Spec (.of R)) [IsSeparated p]
    (x : Spec (.of R) ⟶ X) (hy : (x ≫ f) ≫ p = 𝟙 _)
    (hd : DiscreteTopology ↑(pullback f (x ≫ f))) :
    f.QuasiFiniteAt (x (closedPoint R)) := by
  let e := rationalFiberHomeo f p (x ≫ f) hy
  have : DiscreteTopology (f ⁻¹' {f (x (closedPoint R))}) := e.discreteTopology
  have := (f.fiberHomeo (f (x (closedPoint R)))).symm.discreteTopology
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

end Kummer
