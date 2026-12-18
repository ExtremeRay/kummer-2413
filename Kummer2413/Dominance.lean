module

public import Kummer2413.AffineImage
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Kummer2413.CurvePrime
public import Kummer2413.Geometry
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Dimension bounds for dominant morphisms of varieties -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Kummer

universe u

variable {R : Type u} [Field R] {X Y : Scheme.{u}} {A : CommRingCat.{u}}

theorem scheme_dim_eq (X : Scheme.{u}) : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

theorem local_dim_le (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [scheme_dim_eq, ringKrullDim_stalk_eq_coheight]
  exact Order.coheight_le_krullDim x

theorem affine_dim (A : CommRingCat.{u}) :
    topologicalKrullDim (Spec A) = ringKrullDim A :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A

/-- For a finite cover, every point in the closure of the image is in the
closure of the image of one chart. -/
theorem affine_chart_of_closure [CompactSpace X] (g : X ⟶ Y)
    (z : Y) (hz : z ∈ closure (Set.range g)) :
    ∃ (B : CommRingCat.{u}) (i : Spec B ⟶ X), IsOpenImmersion i ∧
      z ∈ closure (Set.range (i ≫ g)) := by
  let U := X.affineCover.finiteSubcover
  have he : Set.range g = ⋃ i, Set.range (U.f i ≫ g) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, a, rfl⟩ := U.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩
    · intro hy
      obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨U.f i a, rfl⟩
  rw [he, closure_iUnion_of_finite] at hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  have ha : ∃ B, U.X i = Spec B := by
    exact ⟨_, rfl⟩
  suffices ∀ (T : Scheme.{u}) (j : T ⟶ X), IsOpenImmersion j →
      z ∈ closure (Set.range (j ≫ g)) → (∃ B, T = Spec B) →
      ∃ (B : CommRingCat.{u}) (k : Spec B ⟶ X), IsOpenImmersion k ∧
        z ∈ closure (Set.range (k ≫ g)) from this _ (U.f i) inferInstance hi ha
  rintro T j hj hz' ⟨B, rfl⟩
  exact ⟨B, j, hj, hz'⟩

/-- In the affine target case, use coheights in the prime spectrum. The closed
irreducible set associated to each prime has dimension bounded by a source chart. -/
theorem dim_affine_of_dense (p : Spec A ⟶ Spec (.of R)) [LocallyOfFiniteType p]
    (g : X ⟶ Spec A) [QuasiCompact g] [LocallyOfFiniteType g] [IsDominant g] :
    topologicalKrullDim (Spec A) ≤ topologicalKrullDim X := by
  have := QuasiCompact.compactSpace_of_compactSpace g
  rw [affine_dim, ringKrullDim, Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro z
  obtain ⟨B, i, hi, hz⟩ := affine_chart_of_closure g z (g.denseRange z)
  rw [← dim_quotient_eq_coheight]
  have hb := dim_quotient_le_of_mem_closure p (i ≫ g) z hz
  rw [← affine_dim] at hb
  exact hb.trans i.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Dominant quasi-compact finite type morphisms do not raise dimension.
An affine open in the target pulls back to an open in the source. -/
theorem dimension_of_dominant (p : Y ⟶ Spec (.of R)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f] [IsDominant f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [scheme_dim_eq, Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  obtain ⟨A, i, hi, ⟨a, rfl⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ ⊤ from trivial)
  have : IsDominant (pullback.snd f i) := by
    constructor
    intro b
    rw [Scheme.Pullback.range_snd]
    exact i.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage (f.denseRange _)
  rw [coheight_eq_of_isOpenImmersion]
  refine le_trans (b := topologicalKrullDim (Spec A)) ?_
    ((dim_affine_of_dense (i ≫ p) (pullback.snd f i)).trans
      (pullback.fst f i).isOpenEmbedding.isInducing.topologicalKrullDim_le)
  rw [scheme_dim_eq]
  exact Order.coheight_le_krullDim a

end Kummer
