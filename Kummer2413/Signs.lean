module

public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The two signs of a uniformizer

This is the existence part of Corollary 1.2.3 in the discrete valuation case.
For a fixed choice of positive uniformizer, the sign of a nonzero fraction
is the sign of the residue of its unit part. We need existence and convexity
of these orders, but not the classification of all compatible orders.
-/

public section

open IsLocalRing IsDiscreteValuationRing

namespace Kummer

variable {V K R : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (e : ResidueField V →+* R) {t : V} (ht : Irreducible t)

private def PositivePart (t : V) (x : K) : Prop :=
  ∃ (n : ℤ) (a : V), 0 < e (residue V a) ∧ x = algebraMap V K t ^ n * algebraMap V K a

include ht

omit [IsDomain V] [IsDiscreteValuationRing V] in
private lemma uniformizer_ne_zero : algebraMap V K t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr ht.ne_zero

omit [IsStrictOrderedRing R] in
private lemma positivePart_ne {x : K} (hx : PositivePart e t x) : x ≠ 0 := by
  obtain ⟨n, a, ha, rfl⟩ := hx
  exact mul_ne_zero (zpow_ne_zero _ (uniformizer_ne_zero ht))
    ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr
      (ne_zero_of_map (ne_zero_of_map ha.ne')))

private lemma positivePart_add_aux {n m : ℤ} (hnm : n ≤ m) {a b : V}
    (ha : 0 < e (residue V a)) (hb : 0 < e (residue V b)) :
    PositivePart e t (algebraMap V K t ^ n * algebraMap V K a +
      algebraMap V K t ^ m * algebraMap V K b) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hnm
  refine ⟨n, a + t ^ k * b, ?_, ?_⟩
  · have hzero : residue V t = 0 := (residue_eq_zero_iff _).mpr ht.not_isUnit
    simp only [map_add, map_mul, map_pow, hzero, map_zero]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg (pow_nonneg le_rfl _) hb.le)
  · rw [zpow_add₀ (uniformizer_ne_zero ht), zpow_natCast, map_add, map_mul, map_pow,
      mul_add, mul_assoc]

private lemma positivePart_add {x y : K} (hx : PositivePart e t x) (hy : PositivePart e t y) :
    PositivePart e t (x + y) := by
  obtain ⟨n, a, ha, rfl⟩ := hx
  obtain ⟨m, b, hb, rfl⟩ := hy
  rcases le_total n m with h | h
  · exact positivePart_add_aux e ht h ha hb
  · rw [add_comm]
    exact positivePart_add_aux e ht h hb ha

private lemma positivePart_mul {x y : K} (hx : PositivePart e t x) (hy : PositivePart e t y) :
    PositivePart e t (x * y) := by
  obtain ⟨n, a, ha, rfl⟩ := hx
  obtain ⟨m, b, hb, rfl⟩ := hy
  refine ⟨n + m, a * b, by rw [map_mul, map_mul]; exact mul_pos ha hb, ?_⟩
  rw [zpow_add₀ (uniformizer_ne_zero ht), map_mul, mul_mul_mul_comm]

private lemma positivePart_or_neg {x : K} (hx : x ≠ 0) :
    PositivePart e t x ∨ PositivePart e t (-x) := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible ht hx
  have hu : e (residue V u) ≠ 0 := ((u.isUnit.map (residue V)).map e).ne_zero
  rw [Units.smul_def, Algebra.smul_def, mul_comm]
  rcases lt_or_gt_of_ne hu with h | h
  · exact .inr ⟨n, -u, by rw [map_neg, map_neg]; exact neg_pos.mpr h,
      by rw [map_neg, mul_neg]⟩
  · exact .inl ⟨n, u, h, rfl⟩

omit ht in
private lemma convex_of_positive_residue [LinearOrder K] [IsStrictOrderedRing K]
    (hp : ∀ a : V, 0 < e (residue V a) → 0 < algebraMap V K a)
    (a b : K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : IsLocalization.IsInteger V b) :
    IsLocalization.IsInteger V a := by
  obtain ⟨d, rfl⟩ := hb
  by_cases h : a = 0
  · exact ⟨0, (map_zero _).trans h.symm⟩
  rcases ValuationRing.isInteger_or_isInteger V a with hmem | ⟨c, hc⟩
  · exact hmem
  by_cases hu : IsUnit c
  · obtain ⟨z, hz⟩ := hu.exists_right_inv
    refine ⟨z, ?_⟩
    apply mul_left_cancel₀ (inv_ne_zero h)
    rw [inv_mul_cancel₀ h, ← hc, ← map_mul, hz, map_one]
  · have hzero : residue V c = 0 := (residue_eq_zero_iff _).mpr hu
    have hpos := hp (1 - c * d) (by simp [hzero])
    rw [map_sub, map_one, map_mul, hc, sub_pos] at hpos
    exact False.elim (hpos.not_ge ((inv_mul_cancel₀ h).symm.le.trans
      (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr ha))))

/-- Choose the order making the distinguished uniformizer positive and
giving every unit the sign prescribed by the residue-field embedding. -/
theorem exists_order_with_sign :
    ∃ (_ : LinearOrder K) (_ : IsStrictOrderedRing K), 0 < algebraMap V K t ∧
      (∀ a b : K, 0 ≤ a → a ≤ b → IsLocalization.IsInteger V b →
        IsLocalization.IsInteger V a) ∧
      (∀ a : V, 0 < e (residue V a) → 0 < algebraMap V K a) := by
  classical
  let C : Subsemiring K :=
    { carrier := {x | x = 0 ∨ PositivePart e t x}
      zero_mem' := Or.inl rfl
      one_mem' := Or.inr ⟨0, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y (rfl | hx) hy
        · rwa [zero_add]
        rcases hy with rfl | hy
        · rw [add_zero]; exact .inr hx
        · exact .inr (positivePart_add e ht hx hy)
      mul_mem' := by
        rintro x y (rfl | hx) hy
        · exact .inl (zero_mul _)
        rcases hy with rfl | hy
        · exact .inl (mul_zero _)
        · exact .inr (positivePart_mul e ht hx hy) }
  have hp : C.toAddSubmonoid.IsPointed := by
    rintro x (rfl | hx) (h | hy)
    · rfl
    · rfl
    · exact neg_eq_zero.mp h
    · exact False.elim (positivePart_ne e ht (positivePart_add e ht hx hy) (add_neg_cancel x))
  have hspan : C.toAddSubmonoid.IsSpanning := by
    intro x
    by_cases h : x = 0
    · exact .inl (.inl h)
    exact (positivePart_or_neg e ht h).imp Or.inr Or.inr
  let _ : LinearOrder K := LinearOrder.ofAddSubmonoid hp hspan
  have : IsOrderedRing K := IsOrderedRing.ofSubsemiring hp
  have pos (x : K) (hx : PositivePart e t x) : 0 < x := by
    apply lt_of_le_of_ne _ (positivePart_ne e ht hx).symm
    change x - 0 ∈ C
    rw [sub_zero]
    exact Or.inr hx
  have hu (a : V) (ha : 0 < e (residue V a)) : 0 < algebraMap V K a :=
    pos _ ⟨0, a, ha, by simp⟩
  exact ⟨inferInstance, inferInstance, pos _ ⟨1, 1, by simp, by simp⟩,
    convex_of_positive_residue e hu, hu⟩

include e

/-- Existence of a compatible order. Applying this also to `-t` gives the other sign. -/
theorem exists_order_of_uniformizer :
    ∃ (_ : LinearOrder K) (_ : IsStrictOrderedRing K), 0 < algebraMap V K t ∧
      ∀ a b : K, 0 ≤ a → a ≤ b → IsLocalization.IsInteger V b →
        IsLocalization.IsInteger V a := by
  obtain ⟨o, ho, hp, hc, _⟩ := exists_order_with_sign (K := K) e ht
  exact ⟨o, ho, hp, hc⟩

/-- A totally nonnegative element with at most a simple pole is integral.
Convexity puts `t * a` in the valuation ring. The two signs of `t` force its
residue to vanish, since otherwise the residue would fix its sign. -/
theorem isInteger_of_nonneg_and_bound (a : K)
    (hnn : ∀ [LinearOrder K] [IsStrictOrderedRing K], 0 ≤ a)
    (hb : ∀ [LinearOrder K] [IsStrictOrderedRing K],
      0 < algebraMap V K t → ∃ n : ℕ, algebraMap V K t * a ≤ n) :
    IsLocalization.IsInteger V a := by
  have hlift : ∃ c : V, algebraMap V K c = algebraMap V K t * a ∧ 0 ≤ e (residue V c) := by
    obtain ⟨_, _, hp, hc, hu⟩ := exists_order_with_sign (K := K) e ht
    obtain ⟨n, hn⟩ := hb hp
    have hta := mul_nonneg hp.le hnn
    obtain ⟨c, he⟩ := hc _ _ hta hn ⟨n, map_natCast _ _⟩
    refine ⟨c, he, le_of_not_gt fun hneg ↦ ?_⟩
    have hpos := hu (-c) (by rw [map_neg, map_neg]; exact neg_pos.mpr hneg)
    rw [map_neg, he, neg_pos] at hpos
    exact hpos.not_ge hta
  obtain ⟨c, hc, he⟩ := hlift
  have ht' : Irreducible (-t) := by
    rw [irreducible_iff_uniformizer, Ideal.span_singleton_neg]
    exact (irreducible_iff_uniformizer t).mp ht
  obtain ⟨_, _, hp, _, hu⟩ := exists_order_with_sign (K := K) e ht'
  rw [map_neg, neg_pos] at hp
  have hz : e (residue V c) = 0 := by
    apply le_antisymm _ he
    apply le_of_not_gt
    intro h
    have hpos := hu c h
    rw [hc] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hp.le hnn)
  have hm := (residue_eq_zero_iff c).mp (e.injective (hz.trans (map_zero e).symm))
  rw [(irreducible_iff_uniformizer t).mp ht, Ideal.mem_span_singleton] at hm
  obtain ⟨d, rfl⟩ := hm
  rw [map_mul] at hc
  exact ⟨d, mul_left_cancel₀ (uniformizer_ne_zero ht) hc⟩

end Kummer
