module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Zariski tangents at rational points

For a section `x` of `pX : X ⟶ Spec R`, the tangent vectors are derivations of
the local ring at `x` into `R`, where scalars act through evaluation at `x`.
We spell out the derivation identities as a submodule of functions so that all
the scalar actions are explicit, even when comparing several different points.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y Z : Scheme.{u}}

/-- The Zariski tangent space at a rational point, in the derivation model.
The third condition says that the derivation kills constants from the base. -/
def Tangent (pX : X ⟶ Spec (.of R)) (x : Spec (.of R) ⟶ X) :
    Submodule R (X.presheaf.stalk (x (closedPoint R)) → R) where
  carrier := { D |
    (∀ a b, D (a + b) = D a + D b) ∧
    (∀ a b, D (a * b) = Scheme.stalkClosedPointTo x a * D b +
      Scheme.stalkClosedPointTo x b * D a) ∧
    (∀ c, D (pX.stalkMap (x (closedPoint R)) c) = 0) }
  zero_mem' := by simp
  add_mem' := by
    rintro D E ⟨Da, Dm, Dc⟩ ⟨Ea, Em, Ec⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun c ↦ ?_⟩
    · simp only [Pi.add_apply, Da, Ea]
      ac_rfl
    · simp only [Pi.add_apply, Dm, Em, mul_add]
      ac_rfl
    · simp [Dc, Ec]
  smul_mem' := by
    rintro c D ⟨Da, Dm, Dc⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Da, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul, Dm, mul_add]
      ac_rfl
    · simp [Dc]

variable {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)} {pZ : Z ⟶ Spec (.of R)}
  {x : Spec (.of R) ⟶ X} {y : Spec (.of R) ⟶ Y} {z : Spec (.of R) ⟶ Z}

/-- The differential is given by precomposing a derivation with the local ring map.
The equality `hx` permits specifying a common image point in a commutative diagram. -/
def tangentMap (f : X ⟶ Y) (hf : f ≫ pY = pX) (hx : x ≫ f = y) :
    Tangent pX x →ₗ[R] Tangent pY y := by
  subst y
  refine
    { toFun := fun D ↦ ⟨fun a ↦ D.val ((f.stalkMap (x (closedPoint R))).hom a), ?_⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun c ↦ ?_⟩
  · exact (congrArg D.val ((f.stalkMap (x (closedPoint R))).hom.map_add a b)).trans
      (D.property.1 _ _)
  · rw [Scheme.stalkClosedPointTo_comp]
    exact (congrArg D.val ((f.stalkMap (x (closedPoint R))).hom.map_mul a b)).trans
      (D.property.2.1 _ _)
  · subst pX
    have h := D.property.2.2 c
    rw [Scheme.Hom.stalkMap_comp] at h
    exact h

lemma tangentMap_apply (f : X ⟶ Y) (hf : f ≫ pY = pX) (D : Tangent pX x)
    (a : Y.presheaf.stalk (f (x (closedPoint R)))) :
    (tangentMap (x := x) f hf rfl D).val a = D.val (f.stalkMap (x (closedPoint R)) a) :=
  rfl

@[simp]
theorem tangentMap_id (pX : X ⟶ Spec (.of R)) (x : Spec (.of R) ⟶ X) :
    tangentMap (x := x) (𝟙 X) (Category.id_comp pX) (Category.comp_id x) =
      LinearMap.id := by
  apply LinearMap.ext
  intro D
  apply Subtype.ext
  funext a
  change D.val ((𝟙 X : X ⟶ X).stalkMap (x (closedPoint R)) a) = D.val a
  rw [Scheme.Hom.stalkMap_id]
  rfl

/-- Chain rule for differentials of scheme morphisms. -/
theorem tangentMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ pY = pX) (hg : g ≫ pZ = pY) (hx : x ≫ f = y) (hy : y ≫ g = z) :
    tangentMap (f ≫ g) (by rw [Category.assoc, hg, hf]) (by rw [← Category.assoc, hx, hy]) =
      (tangentMap g hg hy).comp (tangentMap f hf hx) := by
  subst y z
  apply LinearMap.ext
  intro D
  apply Subtype.ext
  funext a
  change D.val ((f ≫ g : X ⟶ Z).stalkMap (x (closedPoint R)) a) =
    D.val (f.stalkMap (x (closedPoint R)) (g.stalkMap (f (x (closedPoint R))) a))
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- Passing to tangent spaces preserves a commutative square of pointed schemes. -/
theorem tangentMap_square {W : Scheme.{u}} {pW : W ⟶ Spec (.of R)} {w : Spec (.of R) ⟶ W}
    (i : W ⟶ X) (f : X ⟶ Y) (g : W ⟶ Z) (j : Z ⟶ Y)
    (hi : i ≫ pX = pW) (hf : f ≫ pY = pX) (hg : g ≫ pZ = pW) (hj : j ≫ pY = pZ)
    (hwi : w ≫ i = x) (hxf : x ≫ f = y) (hwg : w ≫ g = z) (hzj : z ≫ j = y)
    (h : i ≫ f = g ≫ j) :
    (tangentMap f hf hxf).comp (tangentMap i hi hwi) =
      (tangentMap j hj hzj).comp (tangentMap g hg hwg) := by
  rw [← tangentMap_comp, ← tangentMap_comp]
  congr 1

/-- In particular, closed immersions induce injections on tangent spaces. -/
theorem tangentMap_injective (f : X ⟶ Y) [SurjectiveOnStalks f]
    (hf : f ≫ pY = pX) (hx : x ≫ f = y) :
    Function.Injective (tangentMap f hf hx) := by
  subst y
  intro D E h
  apply Subtype.ext
  funext a
  obtain ⟨b, rfl⟩ := f.stalkMap_surjective (x (closedPoint R)) a
  exact congrFun (congrArg Subtype.val h) b

end Kummer
