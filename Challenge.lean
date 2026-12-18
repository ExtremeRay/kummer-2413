module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Kummer's Theorem 2.4.13

This statement is self-contained relative to Mathlib. The proof is in Solution.
The point and the morphism are over the specified base. We use regularity of
the local rings at rational points and the derivation model of Zariski tangents.
The final map is linear by construction, so bijectivity expresses isomorphism.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace Kummer

universe u

section Definitions

variable {R : Type u} [Field R] {X Y : Scheme.{u}}

/-- A variety in §1.1 may have several irreducible components.
Quasi-compact and locally of finite type together mean finite type. -/
def Variety (p : X ⟶ Spec (.of R)) : Prop :=
  AlgebraicGeometry.IsReduced X ∧ IsSeparated p ∧ QuasiCompact p ∧ LocallyOfFiniteType p

/-- All irreducible components have the dimension of the whole space. -/
def Equidimensional (X : Scheme.{u}) : Prop :=
  ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X

/-- We use the regular local ring criterion for smoothness at a rational point
of a variety over a field. In the statements, `x` is a section of the structure map. -/
def SmoothPoint (x : Spec (.of R) ⟶ X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk (x (closedPoint R)))

/-- Every point of every fiber over a real closed field has that field as residue field,
via the map induced by projection. The residue field on the base is canonically `S`. -/
def RealFibered {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (S : Type u) [Field S] [IsRealClosed S] (s : Spec (CommRingCat.of S) ⟶ Y)
    (z : ↑(pullback f s)), IsIso ((pullback.snd f s).residueFieldMap z)

-- Fix the same field-local-ring instance as the derivation module.
attribute [local instance 2000] Field.instIsLocalRing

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

variable {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)}
  {x : Spec (.of R) ⟶ X} {y : Spec (.of R) ⟶ Y}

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

end Definitions

/-- Mario Kummer, *From Hyperbolic Polynomials to Real Fibered Morphisms*
(2016), Theorem 2.4.13, p. 23. For a dominant real fibered morphism of
equidimensional varieties over a real closed field, the differential at a
rational point where both varieties are smooth is a linear isomorphism. -/
theorem theorem_2_4_13 {R : Type u} [Field R] [IsRealClosed R] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of R)) (pY : Y ⟶ Spec (.of R))
    (hX : Variety pX) (hY : Variety pY)
    (heX : Equidimensional X) (_heY : Equidimensional Y)
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hd : IsDominant f) (hr : RealFibered f)
    (x : Spec (.of R) ⟶ X) (hx : x ≫ pX = 𝟙 _)
    (hsx : SmoothPoint x) (hsy : SmoothPoint (x ≫ f)) :
    Function.Bijective (tangentMap (x := x) f hf rfl) := by
  sorry

end Kummer
