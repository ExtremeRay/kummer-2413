module

public import Kummer2413.DimensionLower
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Dimension bound at an image specialization

For an affine morphism of finite-type schemes over a field, each point in the
closure of the image defines an integral closed subscheme of dimension at
most that of the source.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace Kummer

universe u

/-- Every point of the closure of the image contains the kernel on coordinate
rings. Quotienting by that kernel gives an injection of finite-type algebras. -/
theorem dim_quotient_le_of_mem_closure {R : Type u} [Field R] {A B : CommRingCat.{u}}
    (pA : Spec A ⟶ Spec (.of R)) (g : Spec B ⟶ Spec A)
    [LocallyOfFiniteType pA] [LocallyOfFiniteType g] (z : Spec A)
    (hz : z ∈ closure (Set.range g)) : ringKrullDim (A ⧸ z.asIdeal) ≤ ringKrullDim B := by
  obtain ⟨p, rfl⟩ : ∃ p, Spec.map p = pA := ⟨_, Spec.map_preimage pA⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  have hker : RingHom.ker φ.hom ≤ z.asIdeal := by
    change z ∈ closure (Set.range (PrimeSpectrum.comap φ.hom)) at hz
    rw [PrimeSpectrum.closure_range_comap] at hz
    exact hz
  have hp : p.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹LocallyOfFiniteType (Spec.map p)›
  have hφ : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹LocallyOfFiniteType (Spec.map φ)›
  let := p.hom.toAlgebra
  let := (φ.hom.comp p.hom).toAlgebra
  have : Algebra.FiniteType R A := hp
  have : Algebra.FiniteType R B := hφ.comp hp
  let ι : A ⧸ RingHom.ker φ.hom →ₐ[R] B :=
    { φ.hom.kerLift with commutes' := fun r ↦ φ.hom.kerLift_mk (p.hom r) }
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hker)
    (Ideal.Quotient.factor_surjective hker)).trans
      (ringKrullDim_le_of_injective ι φ.hom.kerLift_injective)

end Kummer
