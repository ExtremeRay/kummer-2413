module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Varieties and rational points

We use structure morphisms to keep every base and compatibility map explicit.
See §1.1 and §2.4 of Kummer's dissertation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X : Scheme.{u}}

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

/-- An irreducible curve, without any nonsingularity assumption. -/
def IrreducibleCurve (p : X ⟶ Spec (.of R)) : Prop :=
  Variety p ∧ IrreducibleSpace X ∧ topologicalKrullDim X = 1

end Kummer
