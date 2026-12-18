module

public import Kummer2413.Geometry
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Components through a point

Take the reduced induced closed subscheme on an irreducible component.
Equidimensionality fixes its dimension. The stalk on the component is a
quotient of the original stalk, giving the local dimension comparison.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace Kummer

universe u

/-- The vanishing ideal of a closed set gives it a reduced scheme structure. -/
theorem reduced_vanishing_subscheme {X : Scheme.{u}} (C : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal C
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U'
  let U : X.affineOpens := U'
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U.val) ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced (I.ideal U)).mp
  unfold I
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

/-- Every point of an equidimensional scheme belongs to an integral closed
subscheme of the full dimension. No uniqueness of the component is needed. -/
theorem exists_integral_component (X : Scheme.{u}) (x : X) (h : Equidimensional X) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (z : Z),
      IsClosedImmersion i ∧ AlgebraicGeometry.IsIntegral Z ∧ i z = x ∧
      topologicalKrullDim Z = topologicalKrullDim X := by
  let C : TopologicalSpace.Closeds X :=
    ⟨irreducibleComponent x, isClosed_irreducibleComponent⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : AlgebraicGeometry.IsReduced I.subscheme := reduced_vanishing_subscheme C
  have hi : IrreducibleSpace I.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := x))
  refine ⟨I.subscheme, I.subschemeι, ⟨x, mem_irreducibleComponent⟩, inferInstance,
    isIntegral_of_irreducibleSpace_of_isReduced _, rfl, ?_⟩
  exact h _ (irreducibleComponent_mem_irreducibleComponents x)

/-- A closed immersion is surjective on stalks, so local dimension cannot increase. -/
theorem stalk_dim_le_of_closedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (z : Z) : ringKrullDim (Z.presheaf.stalk z) ≤ ringKrullDim (X.presheaf.stalk (i z)) :=
  ringKrullDim_le_of_surjective (i.stalkMap z).hom (i.stalkMap_surjective z)

end Kummer
