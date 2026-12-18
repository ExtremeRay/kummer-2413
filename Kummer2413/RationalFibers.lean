module

public import Kummer2413.RealFibered
public import Kummer2413.Dimension
public import Kummer2413.Geometry

/-! # Quasi-finiteness at real points (the fiber argument of Lemma 2.4.1) -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Each rational point of a separated scheme over a field is closed. -/
theorem point_closed_of_residue_iso (p : X ⟶ Spec (.of R)) [IsSeparated p]
    (x : X) (h : IsIso (p.residueFieldMap x)) : IsClosed ({x} : Set X) := by
  have : IsClosedImmersion ((Spec (.of R)).fromSpecResidueField (p x)) :=
    .of_isPreimmersion _ (isClosed_discrete _)
  have : IsClosedImmersion (X.fromSpecResidueField x ≫ p) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have := IsClosedImmersion.of_comp (X.fromSpecResidueField x) p
  rw [← X.range_fromSpecResidueField]
  exact (X.fromSpecResidueField x).isClosedEmbedding.isClosed_range

/-- If all points of a separated scheme locally of finite type over a field are
rational, it has dimension at most zero, hence is locally Artinian and discrete. -/
theorem discrete_of_rational (p : X ⟶ Spec (.of R)) [LocallyOfFiniteType p] [IsSeparated p]
    (h : ∀ x : X, IsIso (p.residueFieldMap x)) : DiscreteTopology X := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  suffices topologicalKrullDim X ≤ 0 by
    have := IsLocallyArtinian.of_topologicalKrullDim_le_zero this
    infer_instance
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := X))]
  apply Order.krullDim_nonpos_iff_forall_isMax.mpr
  intro x y hxy
  have hm : x ∈ closure ({y} : Set X) := (Scheme.le_iff_specializes.mp hxy).mem_closure
  rw [(point_closed_of_residue_iso p y (h y)).closure_eq, Set.mem_singleton_iff] at hm
  exact hm.ge

/-- No hypothesis of global finiteness of the morphism is needed. -/
theorem RealFibered.quasiFiniteAt [IsRealClosed R] {pX : X ⟶ Spec (.of R)}
    {pY : Y ⟶ Spec (.of R)} {f : X ⟶ Y} (hr : RealFibered f)
    (hX : Variety pX) (hY : Variety pY) (hf : f ≫ pY = pX)
    {x : Spec (.of R) ⟶ X} (hx : x ≫ pX = 𝟙 _) : f.QuasiFiniteAt (x (closedPoint R)) := by
  have : IsSeparated pY := hY.2.1
  have : IsSeparated (f ≫ pY) := hf.symm ▸ hX.2.1
  have : LocallyOfFiniteType (f ≫ pY) := hf.symm ▸ hX.2.2.2
  have := IsSeparated.of_comp f pY
  have := locallyOfFiniteType_of_comp f pY
  apply quasiFiniteAt_of_discrete_pullback f pY x (by rw [Category.assoc, hf, hx])
  exact discrete_of_rational (pullback.snd f (x ≫ f)) (hr R (x ≫ f))

end Kummer
