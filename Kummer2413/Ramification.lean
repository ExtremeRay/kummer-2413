module

public import Kummer2413.TangentDimension

/-!
# A local obstruction to surjectivity of the differential

When a map of local rings preserves nonzero first-order terms, it takes
independent cotangent directions to independent directions. At rational
points this allows extending any tangent vector from the target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer

universe u

section LocalRing

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

/-- Injectivity on cotangent spaces preserves independence when the residue
field map is surjective. -/
theorem cotangent_independent_image (f : A →+* B) [IsLocalHom f]
    (hs : Function.Surjective ((residue B).comp f))
    (hf : ∀ a ∈ maximalIdeal A, f a ∈ maximalIdeal B ^ 2 → a ∈ maximalIdeal A ^ 2)
    {ι : Type*} [Fintype ι] (v : ι → maximalIdeal A) (w : ι → maximalIdeal B)
    (hw : ∀ i, f (v i) = w i)
    (hv : LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (v i))) :
    LinearIndependent (ResidueField B) (fun i ↦ (maximalIdeal B).toCotangent (w i)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  choose c hc using fun i ↦ hs (g i)
  have hB : ((∑ i, f (c i) • w i : maximalIdeal B) : B) ∈ maximalIdeal B ^ 2 := by
    rw [← Ideal.toCotangent_eq_zero, ← toCotangentSpace_apply, map_sum]
    simp only [map_smulₛₗ, toCotangentSpace_apply, ← RingHom.comp_apply, hc]
    exact hg
  have hA : ((∑ i, c i • v i : maximalIdeal A) : A) ∈ maximalIdeal A ^ 2 := by
    apply hf _ (Submodule.coe_mem _)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul, map_sum, map_mul, hw]
      at hB ⊢
    exact hB
  rw [← Ideal.toCotangent_eq_zero, ← toCotangentSpace_apply, map_sum] at hA
  simp only [map_smulₛₗ, toCotangentSpace_apply] at hA
  intro i
  rw [← hc i, RingHom.comp_apply, ← ResidueField.map_residue, hv _ hA i, map_zero]

end LocalRing

variable {R : Type u} [Field R] {X Y : Scheme.{u}}
  {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)} {x : Spec (.of R) ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
/-- If the differential misses a tangent direction, some local parameter on
the target has zero linear term after pullback. -/
theorem exists_ramified_of_not_surjective (f : X ⟶ Y)
    (hf : f ≫ pY = pX) (hx : x ≫ pX = 𝟙 _)
    [IsNoetherianRing (Y.presheaf.stalk (f (x (closedPoint R))))]
    (h : ¬ Function.Surjective (tangentMap (x := x) f hf rfl)) :
    ∃ a : Y.presheaf.stalk (f (x (closedPoint R))),
      a ∈ maximalIdeal _ ∧ a ∉ maximalIdeal _ ^ 2 ∧
      f.stalkMap (x (closedPoint R)) a ∈ maximalIdeal _ ^ 2 := by
  let A := Y.presheaf.stalk (f (x (closedPoint R)))
  let B := X.presheaf.stalk (x (closedPoint R))
  let φ : A →+* B := (f.stalkMap (x (closedPoint R))).hom
  have hy : (x ≫ f) ≫ pY = 𝟙 _ := by rw [Category.assoc, hf, hx]
  obtain ⟨sY, hsY, hTY⟩ := Tangent.exists_section hy
  obtain ⟨sX, hsX, hTX⟩ := Tangent.exists_section hx
  have hs : Function.Surjective ((residue B).comp φ) := by
    intro r
    let e := ResidueField.lift (Scheme.stalkClosedPointTo x).hom
    refine ⟨sY (e r), e.injective ?_⟩
    have hsec := hsY (e r)
    rw [Scheme.stalkClosedPointTo_comp] at hsec
    exact hsec
  by_contra hn
  have hφ : ∀ a ∈ maximalIdeal A, φ a ∈ maximalIdeal B ^ 2 → a ∈ maximalIdeal A ^ 2 := by
    intro a ha hb
    by_contra hc
    exact hn ⟨a, ha, hc, hb⟩
  apply h
  intro D
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  choose v hv using fun i ↦ (maximalIdeal A).toCotangent_surjective (b i)
  have hspan : Submodule.span A (Set.range v) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show (maximalIdeal A).toCotangent ∘ v = b from funext hv]
    exact b.span_eq
  let w := fun i ↦ (⟨φ (v i), map_nonunit φ _ (v i).property⟩ : maximalIdeal B)
  have hw := cotangent_independent_image φ hs hφ v w (fun _ ↦ rfl)
    ((show (fun i ↦ (maximalIdeal A).toCotangent (v i)) = b from funext hv).symm ▸
      b.linearIndependent)
  obtain ⟨E, hE⟩ := Tangent.exists_of_independent hsX hTX w hw (fun i ↦ D.val (v i : A))
  exact ⟨E, Tangent.eq_of_span hsY hTY v hspan _ _ hE⟩

end Kummer
