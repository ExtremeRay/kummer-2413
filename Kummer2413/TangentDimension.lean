module

public import Kummer2413.Tangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tangent dimension at a rational point

Lifts of a basis of the cotangent space generate the maximal ideal by
Nakayama's lemma. Evaluating a derivation on these lifts gives coordinates.
Conversely, any choice of values defines a derivation via the linear term
of a local function in the cotangent space.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer.Tangent

universe u

variable {R : Type u} [Field R]

section LocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A]
  (s : R →+* A) (ev : A →+* R) [IsLocalHom ev] (hs : ∀ r, ev (s r) = r)

private lemma ev_zero (a : maximalIdeal A) : ev a = 0 := by
  have h := (residue_eq_zero_iff (a : A)).mpr a.property
  rw [← ResidueField.lift_residue_apply ev, h, map_zero]

/-- Subtract the constant term of a germ. -/
private def centered (hs : ∀ r, ev (s r) = r) (a : A) : maximalIdeal A :=
  ⟨a - s (ev a), by
    rw [← residue_eq_zero_iff]
    apply (ResidueField.lift ev).injective
    rw [ResidueField.lift_residue_apply, map_sub, hs, sub_self, map_zero]⟩

include hs in
private lemma centered_add (a b : A) :
    centered s ev hs (a + b) = centered s ev hs a + centered s ev hs b := by
  apply Subtype.ext
  change a + b - s (ev (a + b)) = (a - s (ev a)) + (b - s (ev b))
  rw [map_add, map_add, sub_add_sub_comm]

include hs in
private lemma centered_mul (a b : A) :
    centered s ev hs (a * b) = a • centered s ev hs b + s (ev b) • centered s ev hs a := by
  apply Subtype.ext
  change a * b - s (ev (a * b)) = a * (b - s (ev b)) + s (ev b) * (a - s (ev a))
  rw [map_mul, map_mul, mul_sub, mul_sub, mul_comm (s (ev b)) a,
    mul_comm (s (ev b)) (s (ev a)), sub_add_sub_cancel]

include hs in
private lemma centered_of_mem (a : maximalIdeal A) : centered s ev hs a = a := by
  apply Subtype.ext
  change (a : A) - s (ev a) = a
  rw [ev_zero, map_zero, sub_zero]

include hs in
private lemma centered_constant (r : R) : centered s ev hs (s r) = 0 := by
  apply Subtype.ext
  change s r - s (ev (s r)) = 0
  rw [hs, sub_self]

/-- The submodule of derivations with scalar inclusion `s` and evaluation map `ev`. -/
def IsDerivationSpace (T : Submodule R (A → R)) : Prop :=
  ∀ D, D ∈ T ↔ (∀ a b, D (a + b) = D a + D b) ∧
    (∀ a b, D (a * b) = ev a * D b + ev b * D a) ∧ (∀ r, D (s r) = 0)

variable {s ev} {T : Submodule R (A → R)} {ι : Type*}

include hs in
/-- Derivations agreeing on generators of the maximal ideal are equal. -/
theorem eq_of_span (hT : IsDerivationSpace s ev T) (v : ι → maximalIdeal A)
    (hspan : Submodule.span A (Set.range v) = ⊤)
    (D E : T) (he : ∀ i, D.val (v i) = E.val (v i)) : D = E := by
  obtain ⟨Da, Dm, Dc⟩ := (hT D.val).mp D.property
  obtain ⟨Ea, Em, Ec⟩ := (hT E.val).mp E.property
  have h : ∀ a : maximalIdeal A, D.val a = E.val a := by
    intro a
    have ha : a ∈ Submodule.span A (Set.range v) := by rw [hspan]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact he i
    | zero =>
      exact (show D.val 0 = 0 by simpa using Dc 0).trans (by simpa using (Ec 0).symm)
    | add a b _ _ ha hb =>
      exact (Da a b).trans ((congrArg₂ (· + ·) ha hb).trans (Ea a b).symm)
    | smul r a _ ha =>
      change D.val (r * a) = E.val (r * a)
      rw [Dm, Em, ha, ev_zero, zero_mul, zero_mul]
  apply Subtype.ext
  funext a
  have eq := h (centered s ev hs a)
  have eq' : (centered s ev hs a : A) + s (ev a) = a := sub_add_cancel _ _
  conv_lhs => rw [← eq', Da, eq, Dc]
  conv_rhs => rw [← eq', Ea, Ec]

include hs in
/-- Values of a derivation on independent cotangent directions can be prescribed arbitrarily. -/
theorem exists_of_independent (hT : IsDerivationSpace s ev T) (v : ι → maximalIdeal A)
    (hv : LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (v i)))
    (w : ι → R) : ∃ D : T, ∀ i, D.val (v i) = w i := by
  let b := Module.Basis.span hv
  obtain ⟨F, hF⟩ := (b.constr (ResidueField A) (fun i ↦ residue A (s (w i)))).exists_extend
  have hFi (i : ι) : F ((maximalIdeal A).toCotangent (v i)) = residue A (s (w i)) := by
    have eq := LinearMap.congr_fun hF (b i)
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply] at eq
    simpa only [b, Module.Basis.coe_span_apply] using eq
  let D : A → R := fun a ↦ ResidueField.lift ev (F (toCotangentSpace A (centered s ev hs a)))
  have hD : D ∈ T := by
    rw [hT]
    refine ⟨fun a c ↦ ?_, fun a c ↦ ?_, fun r ↦ ?_⟩
    · simp only [D, centered_add, map_add]
    · simp only [D, centered_mul, map_add, map_smulₛₗ, RingHom.id_apply,
        smul_eq_mul, map_mul, ResidueField.lift_residue_apply, hs]
    · simp only [D, centered_constant, map_zero]
  refine ⟨⟨D, hD⟩, fun i ↦ ?_⟩
  change D (v i) = w i
  simp only [D, centered_of_mem, toCotangentSpace_apply, hFi, ResidueField.lift_residue_apply, hs]

end LocalRing

variable {X : Scheme.{u}} {pX : X ⟶ Spec (.of R)} {x : Spec (.of R) ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
/-- At a rational point, evaluation splits the inclusion of constants into the stalk. -/
theorem exists_section (hx : x ≫ pX = 𝟙 _) :
    ∃ s : R →+* X.presheaf.stalk (x (closedPoint R)),
      (∀ r, (Scheme.stalkClosedPointTo x).hom (s r) = r) ∧
      IsDerivationSpace s (Scheme.stalkClosedPointTo x).hom (Tangent pX x) := by
  have hi : ∀ y : Spec (.of R) ⟶ Spec (.of R), y = 𝟙 _ →
      IsIso (Scheme.stalkClosedPointTo y) := by
    rintro _ rfl
    rw [Scheme.stalkClosedPointTo, Scheme.Hom.stalkMap_id]
    change IsIso (𝟙 _ ≫ (stalkClosedPointIso (.of R)).hom)
    rw [Category.id_comp]
    infer_instance
  have : IsIso (pX.stalkMap (x (closedPoint R)) ≫ Scheme.stalkClosedPointTo x) := by
    rw [← Scheme.stalkClosedPointTo_comp]
    exact hi _ hx
  let e := asIso (pX.stalkMap (x (closedPoint R)) ≫ Scheme.stalkClosedPointTo x)
  let s := (e.inv ≫ pX.stalkMap (x (closedPoint R))).hom
  let ev := (Scheme.stalkClosedPointTo x).hom
  have hs : ∀ r : R, ev (s r) = r := by
    intro r
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.inv_hom_id) r
  refine ⟨s, hs, ?_⟩
  intro D
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h r
    exact h (e.inv r)
  · intro h c
    obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).2 c
    exact h r

set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation on lifts of a cotangent basis gives coordinates on the tangent space. -/
theorem exists_equiv [IsNoetherianRing (X.presheaf.stalk (x (closedPoint R)))]
    (hx : x ≫ pX = 𝟙 _) :
    Nonempty (Tangent pX x ≃ₗ[R]
      (Fin (Module.finrank (ResidueField (X.presheaf.stalk (x (closedPoint R))))
        (CotangentSpace (X.presheaf.stalk (x (closedPoint R))))) → R)) := by
  obtain ⟨s, hs, hT⟩ := exists_section hx
  let A := X.presheaf.stalk (x (closedPoint R))
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  choose v hv using fun i ↦ (maximalIdeal A).toCotangent_surjective (b i)
  let L : Tangent pX x →ₗ[R] (Fin (Module.finrank (ResidueField A) (CotangentSpace A)) → R) :=
    { toFun := fun D i ↦ D.val (v i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · have hspan : Submodule.span A (Set.range v) = ⊤ := by
      apply CotangentSpace.span_image_eq_top_iff.mp
      rw [← Set.range_comp, show (maximalIdeal A).toCotangent ∘ v = b from funext hv]
      exact b.span_eq
    intro D E he
    exact eq_of_span hs hT v hspan D E (congrFun he)
  · intro w
    have hli : LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (v i)) :=
      (show (fun i ↦ (maximalIdeal A).toCotangent (v i)) = b from funext hv).symm ▸ b.linearIndependent
    obtain ⟨D, hD⟩ := exists_of_independent hs hT v hli w
    exact ⟨D, funext hD⟩

/-- The tangent space at a rational point with Noetherian stalk is finite-dimensional. -/
theorem finite [IsNoetherianRing (X.presheaf.stalk (x (closedPoint R)))]
    (hx : x ≫ pX = 𝟙 _) : Module.Finite R (Tangent pX x) := by
  obtain ⟨e⟩ := exists_equiv hx
  exact Module.Finite.of_injective e.toLinearMap e.injective

theorem finrank_eq_cotangent [IsNoetherianRing (X.presheaf.stalk (x (closedPoint R)))]
    (hx : x ≫ pX = 𝟙 _) :
    Module.finrank R (Tangent pX x) =
      Module.finrank (ResidueField (X.presheaf.stalk (x (closedPoint R))))
        (CotangentSpace (X.presheaf.stalk (x (closedPoint R)))) := by
  obtain ⟨e⟩ := exists_equiv hx
  exact e.finrank_eq.trans (Module.finrank_fin_fun R)

/-- At a regular rational point, the tangent space has the local dimension. -/
theorem finrank_eq_ringKrullDim [IsRegularLocalRing (X.presheaf.stalk (x (closedPoint R)))]
    (hx : x ≫ pX = 𝟙 _) :
    (Module.finrank R (Tangent pX x) : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk (x (closedPoint R))) := by
  rw [finrank_eq_cotangent hx]
  exact (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance

end Kummer.Tangent
