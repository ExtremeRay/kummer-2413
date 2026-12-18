module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# Real fibered scheme morphisms

Definition 2.1.1 and the restriction step in the proof of Theorem 2.4.13.
All the points of the scheme-theoretic fiber are tested, including nonclosed points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Kummer

/-- Every point of every fiber over a real closed field has that field as residue field,
via the map induced by projection. The residue field on the base is canonically `S`. -/
def RealFibered {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (S : Type u) [Field S] [IsRealClosed S] (s : Spec (CommRingCat.of S) ⟶ Y)
    (z : ↑(pullback f s)), IsIso ((pullback.snd f s).residueFieldMap z)

variable {X Y A B : Scheme.{u}}

/-- Surjectivity on stalks implies the induced maps of residue fields are isomorphisms. -/
theorem residueFieldMap_isIso (i : A ⟶ X) [SurjectiveOnStalks i] (a : A) :
    IsIso (i.residueFieldMap a) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(i.residueFieldMap a).hom.injective, ?_⟩
  have h : Function.Surjective (i.stalkMap a ≫ A.residue a) :=
    (A.residue_surjective a).comp (i.stalkMap_surjective a)
  rw [← Scheme.residue_residueFieldMap] at h
  exact Function.Surjective.of_comp (g := X.residue (i a)) h

private theorem residueFieldMap_isIso_of_factor
    (i : A ⟶ X) [SurjectiveOnStalks i] (p : X ⟶ Y) (q : A ⟶ Y) (h : i ≫ p = q)
    (hp : ∀ x, IsIso (p.residueFieldMap x)) (a : A) : IsIso (q.residueFieldMap a) := by
  subst q
  rw [Scheme.residueFieldMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hp (i a)) (residueFieldMap_isIso i a)

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction on the source, including open and closed immersions. -/
theorem RealFibered.precomp {f : X ⟶ Y} (hf : RealFibered f)
    (i : A ⟶ X) [SurjectiveOnStalks i] : RealFibered (i ≫ f) := by
  intro S _ _ s
  let k := pullback.map (i ≫ f) s f s i (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : SurjectiveOnStalks k :=
    MorphismProperty.pullbackMap (P := @SurjectiveOnStalks)
      (inferInstance : SurjectiveOnStalks i) (inferInstance : SurjectiveOnStalks (𝟙 _))
      rfl (Category.id_comp s).symm
  exact residueFieldMap_isIso_of_factor k _ _ (by simp [k]) (hf S s)

/-- If a composite is real fibered so is the first morphism. The canonical map
from the fiber over `B` to the fiber over `Y` is a base change of the diagonal of `j`. -/
theorem RealFibered.of_comp {g : A ⟶ B} {j : B ⟶ Y}
    (h : RealFibered (g ≫ j)) : RealFibered g := by
  intro S _ _ s
  exact residueFieldMap_isIso_of_factor (pullback.mapDesc g s j) _ _ (by simp)
    (h S (s ≫ j))

/-- Restricting a real fibered morphism to a closed subscheme of the source and
factoring through a subscheme of the target preserves real fiberedness. -/
theorem RealFibered.restrict {f : X ⟶ Y} (hf : RealFibered f)
    (i : A ⟶ X) [IsClosedImmersion i] (j : B ⟶ Y) (g : A ⟶ B)
    (h : i ≫ f = g ≫ j) : RealFibered g :=
  RealFibered.of_comp (j := j) (h ▸ hf.precomp i)

end Kummer
