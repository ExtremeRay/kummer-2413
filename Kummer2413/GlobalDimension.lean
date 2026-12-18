module

public import Kummer2413.Component
public import Kummer2413.Dominance
public import Kummer2413.ClosedHeight

/-!
# Comparing the dimensions of the two local rings

Dominance compares the global dimensions. At a closed point of an
equidimensional variety the local dimension is the global dimension.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y : Scheme.{u}}

theorem closed_height_affine {A : CommRingCat.{u}} [AlgebraicGeometry.IsIntegral (Spec A)]
    (p : Spec A ⟶ Spec (.of R)) [LocallyOfFiniteType p] (x : Spec A)
    (hx : IsClosed ({x} : Set (Spec A))) :
    topologicalKrullDim (Spec A) ≤ ringKrullDim ((Spec A).presheaf.stalk x) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = p := ⟨_, Spec.map_preimage p⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType R A := HasRingHomProperty.Spec_iff.mp
    ‹LocallyOfFiniteType (Spec.map φ)›
  have : IsDomain A := (affine_isIntegral_iff A).mp inferInstance
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  rw [affine_dim, ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight]
  exact ringKrullDim_le_height_of_isMaximal R _

theorem closed_height_integral [AlgebraicGeometry.IsIntegral X]
    (p : X ⟶ Spec (.of R)) [LocallyOfFiniteType p] (x : X) (hx : IsClosed ({x} : Set X)) :
    topologicalKrullDim X ≤ ringKrullDim (X.presheaf.stalk x) := by
  obtain ⟨A, i, hi, ⟨a, rfl⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ ⊤ from trivial)
  have : Nonempty (Spec A) := ⟨a⟩
  have := isIntegral_of_isOpenImmersion i
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace⟩
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hc : IsClosed ({a} : Set (Spec A)) := by
    rw [show ({a} : Set (Spec A)) = i ⁻¹' {i a} by ext; simp [i.isOpenEmbedding.injective.eq_iff]]
    exact hx.preimage i.continuous
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion,
    ← ringKrullDim_stalk_eq_coheight]
  exact (dimension_of_dominant p i).trans (closed_height_affine (i ≫ p) a hc)

/-- Passing to a component through the point gives the lower bound. -/
theorem closed_height_eq (p : X ⟶ Spec (.of R)) [LocallyOfFiniteType p]
    (he : Equidimensional X) (x : X) (hx : IsClosed ({x} : Set X)) :
    topologicalKrullDim X = ringKrullDim (X.presheaf.stalk x) := by
  refine le_antisymm ?_ (local_dim_le x)
  obtain ⟨Z, i, z, hi, hZ, rfl, hd⟩ := exists_integral_component X x he
  have hc : IsClosed ({z} : Set Z) := by
    rw [show ({z} : Set Z) = i ⁻¹' {i z} by ext; simp [i.isClosedEmbedding.injective.eq_iff]]
    exact hx.preimage i.continuous
  rw [← hd]
  exact (closed_height_integral (i ≫ p) z hc).trans (stalk_dim_le_of_closedImmersion i z)

/-- The global hypotheses used in the dimension comparison of Theorem 2.4.13.
The target does not need to be equidimensional for this inequality. -/
theorem local_dimension_lower {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)}
    (hX : Variety pX) (hY : Variety pY) (he : Equidimensional X)
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hd : IsDominant f)
    {x : Spec (.of R) ⟶ X} (hx : x ≫ pX = 𝟙 _) :
    ringKrullDim (Y.presheaf.stalk (f (x (closedPoint R)))) ≤
      ringKrullDim (X.presheaf.stalk (x (closedPoint R))) := by
  obtain ⟨_, _, hqc, hft⟩ := hX
  obtain ⟨_, _, _, _⟩ := hY
  have : QuasiCompact (f ≫ pY) := hf.symm ▸ hqc
  have : LocallyOfFiniteType (f ≫ pY) := hf.symm ▸ hft
  have := QuasiCompact.of_comp f pY
  have := locallyOfFiniteType_of_comp f pY
  have : IsClosedImmersion (x ≫ pX) := hx.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have := IsClosedImmersion.of_comp x pX
  have hclosed : IsClosed ({x (closedPoint R)} : Set X) := by
    rw [← Set.range_eq_singleton (f := ⇑x) (fun t ↦ congrArg x (Subsingleton.elim t (closedPoint R)))]
    exact x.isClosedEmbedding.isClosed_range
  exact (local_dim_le _).trans ((dimension_of_dominant pY f).trans
    (closed_height_eq pX he _ hclosed).le)

end Kummer
