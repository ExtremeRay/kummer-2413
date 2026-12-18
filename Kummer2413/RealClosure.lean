module

public import Kummer2413.MaximalOrder
public import Kummer2413.SquareExtension
public import Kummer2413.Weighted
public import Kummer2413.WeightedDegree

/-!
# An ordered embedding into a real closed field

Start with a maximal ordered algebraic extension. The square-root step uses
quadratic algebras. For the odd-degree step, an obstruction to extending
the order across a root gives a smaller odd-degree polynomial with no root.
-/

public section

open Polynomial

namespace Kummer

universe u

namespace RealClosure
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Every odd-degree polynomial over a maximal ordered extension has a root.
If the cone of weighted squares modulo an irreducible odd factor `f` contains
`-1`, lift the weighted squares to a polynomial `p`. The polynomial `p + 1`
is strictly positive and of even degree below twice the degree of `f`, but is
divisible by `f`. The complementary factor has smaller odd degree. -/
theorem odd_root (h : MaxOrdered F) {g : F[X]} (hg : Odd g.natDegree) :
    ∃ a : F, g.IsRoot a := by
  suffices ∀ n : ℕ, ∀ q : F[X], q.natDegree = n → Odd n → ∃ a : F, q.IsRoot a from
    this _ _ rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq ho
    obtain ⟨f, hf, hm, hi, hd⟩ :=
      q.exists_odd_natDegree_monic_irreducible_factor (hq.symm ▸ ho)
    have hfn : f.natDegree ≤ n := hq ▸ natDegree_le_of_dvd hd (by
      intro hzero
      rw [← hq, hzero, natDegree_zero] at ho
      exact ho.pos.false)
    have hp : -1 ∉ weightedCone F (AdjoinRoot f) := by
      intro hneg
      obtain ⟨p, he, hev, hb, hnn, _⟩ := weighted_degree f hm hf.pos (x := -1) hneg
      have hdiv : f ∣ p + 1 := AdjoinRoot.mk_eq_zero.mp (by rw [map_add, he, map_one, neg_add_cancel])
      have hpos : ∀ a : F, 0 < (p + 1).eval a := by
        intro a
        rw [eval_add, eval_one]
        exact add_pos_of_nonneg_of_pos (hnn a) zero_lt_one
      obtain ⟨r, hr⟩ := hdiv
      have hrne : r ≠ 0 := by
        intro heq
        have h₀ := hpos 0
        rw [hr, heq, mul_zero, eval_zero] at h₀
        exact lt_irrefl _ h₀
      have hdeg := congrArg natDegree hr
      rw [natDegree_add_one, natDegree_mul hi.ne_zero hrne] at hdeg
      have hrOdd : Odd r.natDegree := by
        rw [Nat.even_iff] at hev
        rw [Nat.odd_iff] at hf ⊢
        omega
      obtain ⟨b, hb'⟩ := ih r.natDegree (by omega) r rfl hrOdd
      exact (hpos b).ne' (hb'.dvd (dvd_of_mul_left_eq f hr.symm))
    obtain ⟨a, ha⟩ := h f hi _ (weighted_preordering hp) (weighted_positive (AdjoinRoot f))
    exact ⟨a, ha.dvd hd⟩

/-- A maximal ordered extension satisfies Mathlib's real-closed field axioms. -/
theorem real_closed (h : MaxOrdered F) : IsRealClosed F :=
  .of_linearOrderedField (fun ha ↦ sqrt h ha) (fun hg ↦ odd_root h hg)

end RealClosure

/-- Every linearly ordered field admits an order-preserving embedding into a
real closed field of the same universe. -/
theorem exists_realClosed_extension (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (S : Type u) (_ : Field S) (_ : LinearOrder S) (_ : IsStrictOrderedRing S)
      (_ : IsRealClosed S) (ι : K →+* S), StrictMono ι := by
  obtain ⟨S, _, _, _, ι, hι, h⟩ := RealClosure.maximal_extension K
  exact ⟨S, inferInstance, inferInstance, inferInstance, RealClosure.real_closed h, ι, hι⟩

end Kummer
