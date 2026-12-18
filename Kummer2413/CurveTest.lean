module

public import Kummer2413.Geometry
public import Kummer2413.Tangent
public import Kummer2413.RealFibered

/-!
# Testing surjectivity on curves

The curve in the source is allowed to be singular. Only the curve chosen in the
target must be smooth at the point. No hypothesis about the tangent map of the
ambient morphism is built into the curve data.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y : Scheme.{u}}

/-- An irreducible closed curve with a rational point over a specified point.
The structure morphism of the curve is the composite with the inclusion. -/
structure CurveAt (p : X ⟶ Spec (.of R)) (x : Spec (.of R) ⟶ X) where
  C : Scheme.{u}
  i : C ⟶ X
  closed : IsClosedImmersion i
  curve : IrreducibleCurve (i ≫ p)
  z : Spec (.of R) ⟶ C
  through : z ≫ i = x

attribute [instance] CurveAt.closed

variable {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)}
  {x : Spec (.of R) ⟶ X} {y : Spec (.of R) ⟶ Y}

theorem CurveAt.section_eq (D : CurveAt pX x) (hx : x ≫ pX = 𝟙 _) :
    D.z ≫ (D.i ≫ pX) = 𝟙 _ := by
  rw [← Category.assoc, D.through, hx]

/-- The tangent map of the inclusion of a pointed curve. -/
def CurveAt.di (D : CurveAt pX x) :
    Tangent (D.i ≫ pX) D.z →ₗ[R] Tangent pX x :=
  tangentMap D.i rfl D.through

/-- The tangent-line construction in Lemma 2.3.4, used in Proposition 2.3.6. -/
def RealizesDirections (pY : Y ⟶ Spec (.of R)) (y : Spec (.of R) ⟶ Y) : Prop :=
  ∀ v : Tangent pY y, v ≠ 0 → ∃ C : CurveAt pY y,
    SmoothPoint C.z ∧ LinearMap.range C.di = Submodule.span R {v}

/-- The conclusion of the curve lifting step, Lemma 2.3.7, with the marked points. -/
def LiftsCurves (f : X ⟶ Y) (pX : X ⟶ Spec (.of R)) (pY : Y ⟶ Spec (.of R))
    (x : Spec (.of R) ⟶ X) : Prop :=
  ∀ C : CurveAt pY (x ≫ f), SmoothPoint C.z →
    ∃ (D : CurveAt pX x) (g : D.C ⟶ C.C), D.i ≫ f = g ≫ C.i ∧ D.z ≫ g = C.z

/-- The contrapositive of Lemma 2.4.11, with no smoothness assumption on the source. -/
def CurveNonvanishing (R : Type u) [Field R] : Prop :=
  ∀ {A B : Scheme.{u}} (pA : A ⟶ Spec (.of R)) (pB : B ⟶ Spec (.of R)),
    IrreducibleCurve pA → IrreducibleCurve pB →
    ∀ (g : A ⟶ B) (hg : g ≫ pB = pA) (a : Spec (.of R) ⟶ A) (b : Spec (.of R) ⟶ B)
      (hab : a ≫ g = b), a ≫ pA = 𝟙 _ → SmoothPoint b → RealFibered g →
        tangentMap g hg hab ≠ 0

/-- If a line contains a nonzero vector in a subspace, its generator belongs to that
subspace. This is the linear algebra behind the transverse curve argument. -/
theorem mem_of_nonzero_on_line {V : Type*} [AddCommGroup V] [Module R V]
    (M : Submodule R V) {v w : V} (hw : w ≠ 0) (hM : w ∈ M)
    (hl : w ∈ Submodule.span R {v}) : v ∈ M := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hl
  have ha : a ≠ 0 := by
    intro he
    exact hw (by rw [he, zero_smul])
  simpa only [inv_smul_smul₀ ha] using M.smul_mem a⁻¹ hM

/-- The main curve argument of Theorem 2.4.13.
Take any nonzero target direction, realize it on a curve and lift that curve.
The restricted differential gives a nonzero vector in the intersection of the
chosen line with the ambient image, so the entire line is in the image. -/
theorem surjective_of_curve_test
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hx : x ≫ pX = 𝟙 _)
    (hr : RealFibered f) (hdir : RealizesDirections pY (x ≫ f))
    (hlift : LiftsCurves f pX pY x) (hnv : CurveNonvanishing R) :
    Function.Surjective (tangentMap (x := x) f hf rfl) := by
  intro v
  by_cases hv : v = 0
  · exact ⟨0, (map_zero _).trans hv.symm⟩
  obtain ⟨C, hC, hline⟩ := hdir v hv
  obtain ⟨D, g, hsq, hpt⟩ := hlift C hC
  have hg : g ≫ (C.i ≫ pY) = D.i ≫ pX := by
    rw [← Category.assoc, ← hsq, Category.assoc, hf]
  have hne := hnv _ _ D.curve C.curve g hg D.z C.z hpt (D.section_eq hx) hC
    (hr.restrict _ _ _ hsq)
  obtain ⟨u, hu⟩ : ∃ u, tangentMap g hg hpt u ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have hinj : Function.Injective C.di := tangentMap_injective C.i rfl C.through
  have hn : C.di (tangentMap g hg hpt u) ≠ 0 := by
    intro he
    exact hu (hinj (he.trans (map_zero C.di).symm))
  apply mem_of_nonzero_on_line (LinearMap.range (tangentMap (x := x) f hf rfl)) hn
  · refine ⟨D.di u, ?_⟩
    exact LinearMap.congr_fun
      (tangentMap_square D.i f g C.i rfl hf hg rfl D.through rfl hpt C.through hsq) u
  · rw [← hline]
    exact ⟨_, rfl⟩

end Kummer
