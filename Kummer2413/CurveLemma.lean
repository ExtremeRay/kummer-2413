module

public import Kummer2413
public import Kummer2413.CurveTest

/-!
# Nonvanishing of the differential on curves

This proves the contrapositive of Lemma 2.4.11 of Kummer's dissertation.
We allow a singular source curve. Its local dimension is one even when its
tangent dimension is larger. Only the target needs to be regular at the point.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y : Scheme.{u}}
  {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)} {x : Spec (.of R) ⟶ X}

/-- Every rational point of an irreducible curve has local dimension one. -/
theorem IrreducibleCurve.local_dim (hX : IrreducibleCurve pX) (hx : x ≫ pX = 𝟙 _) :
    ringKrullDim (X.presheaf.stalk (x (closedPoint R))) = 1 := by
  obtain ⟨⟨_, _, _, _⟩, _, hd⟩ := hX
  have he : Equidimensional X := by
    intro C hC
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
    subst C
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _
  have : IsClosedImmersion (x ≫ pX) := hx.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have := IsClosedImmersion.of_comp x pX
  have hc : IsClosed ({x (closedPoint R)} : Set X) := by
    rw [← Set.range_eq_singleton (f := ⇑x) fun t ↦ congrArg x (Subsingleton.elim t (closedPoint R))]
    exact x.isClosedEmbedding.isClosed_range
  exact (closed_height_eq pX he _ hc).symm.trans hd

/-- Lemma 2.4.11. If the morphism is real fibered, the differential is nonzero
at a rational point mapping to a smooth point of the target curve. -/
theorem curveNonvanishing (R : Type u) [Field R] [IsRealClosed R] : CurveNonvanishing R := by
  intro A B pA pB hA hB g hg a b hab ha hbreg hr
  subst b
  have hb : (a ≫ g) ≫ pB = 𝟙 _ := by rw [Category.assoc, hg, ha]
  have hq := hr.quasiFiniteAt hA.1 hB.1 hg ha
  have : LocallyOfFiniteType pA := hA.1.2.2.2
  have := LocallyOfFiniteType.isLocallyNoetherian pA
  have hreg : IsRegularLocalRing (B.presheaf.stalk (g (a (closedPoint R)))) := hbreg
  have : IsRegularLocalRing (B.presheaf.stalk ((a ≫ g) (closedPoint R))) := hbreg
  have hd : ringKrullDim (B.presheaf.stalk (g (a (closedPoint R)))) ≤
      ringKrullDim (A.presheaf.stalk (a (closedPoint R))) :=
    le_of_eq ((hB.local_dim hb).trans (hA.local_dim ha).symm)
  have hsurj : Function.Surjective (tangentMap (x := a) g hg rfl) := by
    by_contra hn
    obtain ⟨s, hs, hs', hz⟩ := exists_ramified_of_not_surjective g hg ha hn
    have hev : IsLocalHom (Scheme.stalkClosedPointTo (a ≫ g)).hom := inferInstance
    exact @parameter_survives _ _ R _ _ _ hreg _ _ (dvrNonramification R)
      (Scheme.stalkClosedPointTo (a ≫ g)).hom hev (g.stalkMap (a (closedPoint R))).hom
      inferInstance hq (hr.stalk _) hd s hs hs' hz
  have hdim : Module.finrank R (Tangent pB (a ≫ g)) = 1 := by
    apply Nat.cast_injective (R := WithBot ℕ∞)
    rw [Tangent.finrank_eq_ringKrullDim hb, hB.local_dim hb, Nat.cast_one]
  have := Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.zero_lt_one :
    0 < Module.finrank R (Tangent pB (a ≫ g)))
  obtain ⟨v, hv⟩ := exists_ne (0 : Tangent pB (a ≫ g))
  obtain ⟨w, hw⟩ := hsurj v
  intro hz
  rw [hz] at hw
  exact hv hw.symm

/-- The curve argument in Theorem 2.4.13 once the geometric choice and
lifting of curves are supplied. The main proof instead slices local rings. -/
theorem surjective_by_curves [IsRealClosed R]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (hx : x ≫ pX = 𝟙 _)
    (hr : RealFibered f) (hdir : RealizesDirections pY (x ≫ f))
    (hlift : LiftsCurves f pX pY x) :
    Function.Surjective (tangentMap (x := x) f hf rfl) :=
  surjective_of_curve_test f hf hx hr hdir hlift (curveNonvanishing R)

end Kummer
