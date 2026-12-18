module

public import Kummer2413.LocalCurves

/-!
# Field embeddings in a real fibered extension

A point over an arbitrary extension of a real closed field must already factor
through a rational point of the fiber. Applied to field extensions, this places
the image of every conjugate in the real closed field itself.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Kummer

universe u

variable {K L S E : Type u} [Field K] [Field L] [Field S] [Field E]

private theorem fromResidueField_isIso (s : Spec (.of S)) :
    IsIso ((Spec (.of S)).fromSpecResidueField s) := by
  have hs : s = (𝟙 (Spec (.of S))) (closedPoint S) := Subsingleton.elim _ _
  rw [hs]
  apply +allowSynthFailures isIso_of_mono_of_isSplitEpi
  exact ⟨⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField S _ (𝟙 _)⟩⟩

/-- Every field-valued point of a scheme with trivial residue extensions
factors through the corresponding point over the base field. -/
theorem factor_point_of_residue_iso {X : Scheme.{u}} (p : X ⟶ Spec (.of S))
    (w : Spec (.of E) ⟶ X) (h : ∀ z, IsIso (p.residueFieldMap z)) :
    ∃ b : Spec (.of S) ⟶ X, (w ≫ p) ≫ b = w := by
  let z := w (closedPoint E)
  let i := X.fromSpecResidueField z
  have hi : IsIso (i ≫ p) := by
    have h₁ := h z
    have h₂ := fromResidueField_isIso (p z)
    rw [show i = X.fromSpecResidueField z from rfl,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  let d := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo w))
  have hd : d ≫ i = w := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E X w
  refine ⟨inv (i ≫ p) ≫ i, ?_⟩
  calc
    _ = ((d ≫ i) ≫ p) ≫ inv (i ≫ p) ≫ i := by rw [hd]
    _ = w := by rw [Category.assoc d, Category.assoc d, IsIso.hom_inv_id_assoc, hd]

/-- Every `K`-embedding of a real fibered extension into an overfield of
a real closed `K`-field `S` takes its values in `S`. -/
theorem realFibered_image [IsRealClosed S] [Algebra K L] [Algebra K S]
    [Algebra S E] [Algebra K E] [IsScalarTower K S E]
    (hr : RingRealFibered (algebraMap K L)) (σ : L →ₐ[K] E) (x : L) :
    ∃ s : S, algebraMap S E s = σ x := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let s := Spec.map (CommRingCat.ofHom (algebraMap K S))
  let a := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap S E))
  have hab : a ≫ f = b ≫ s := by
    unfold a f b s
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun k ↦
      (σ.commutes k).trans (IsScalarTower.algebraMap_apply K S E k))
  let w := pullback.lift a b hab
  obtain ⟨c, hc⟩ := factor_point_of_residue_iso (pullback.snd f s) w (hr S s)
  let φ := Spec.preimage (c ≫ pullback.fst f s)
  have he : φ ≫ CommRingCat.ofHom (algebraMap S E) = CommRingCat.ofHom σ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map φ = _ from Spec.map_preimage (c ≫ pullback.fst f s)]
    change b ≫ c ≫ pullback.fst f s = a
    rw [← Category.assoc, ← show w ≫ pullback.snd f s = b from pullback.lift_snd _ _ _, hc]
    exact pullback.lift_fst _ _ _
  exact ⟨φ.hom x, RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x⟩

end Kummer
