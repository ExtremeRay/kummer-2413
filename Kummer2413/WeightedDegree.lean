module

public import Kummer2413.Weighted

/-!
# Degree of weighted sums of squares in a simple extension

Lift each factor before squaring it. The resulting polynomial has degree
strictly below twice the extension degree. Its degree is even because the
positive leading coefficients of the nonzero summands cannot cancel.
-/

public section

open Polynomial

namespace Kummer.RealClosure

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem even_add {p q : F[X]} (hp : Even p.natDegree) (hq : Even q.natDegree)
    (hp' : p = 0 ∨ 0 < p.leadingCoeff) (hq' : q = 0 ∨ 0 < q.leadingCoeff) :
    Even (p + q).natDegree ∧ (p + q = 0 ∨ 0 < (p + q).leadingCoeff) := by
  rcases hp' with rfl | hp'
  · rw [zero_add]; exact ⟨hq, hq'⟩
  rcases hq' with rfl | hq'
  · rw [add_zero]; exact ⟨hp, .inr hp'⟩
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · rw [natDegree_add_eq_right_of_degree_lt h, leadingCoeff_add_of_degree_lt h]
    exact ⟨hq, .inr hq'⟩
  · have hs := add_pos hp' hq'
    have hd : (p + q).degree = q.degree := by
      rw [degree_add_eq_of_leadingCoeff_add_ne_zero hs.ne', h, max_self]
    rw [natDegree_eq_of_degree_eq hd, leadingCoeff_add_of_degree_eq h hs.ne']
    exact ⟨hq, .inr hs⟩
  · rw [natDegree_add_eq_left_of_degree_lt h, leadingCoeff_add_of_degree_lt' h]
    exact ⟨hp, .inr hp'⟩

/-- Polynomial lift with the degree and sign properties needed for odd-degree descent. -/
theorem weighted_degree (f : F[X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    {x : AdjoinRoot f} (hx : Weighted F (AdjoinRoot f) x) :
    ∃ p : F[X], AdjoinRoot.mk f p = x ∧ Even p.natDegree ∧ p.natDegree < 2 * f.natDegree ∧
      (∀ t, 0 ≤ p.eval t) ∧ (p = 0 ∨ 0 < p.leadingCoeff) := by
  induction hx with
  | sq a ha x =>
    let p := AdjoinRoot.modByMonicHom hf x
    have hp : p.natDegree < f.natDegree := by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [show p = g %ₘ f from AdjoinRoot.modByMonicHom_mk hf g]
      exact natDegree_modByMonic_lt _ hf (fun h ↦ by simp [h] at hd)
    refine ⟨C a * p ^ 2, ?_, ?_⟩
    · rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_leftInverse hf x,
        AdjoinRoot.algebraMap_eq]
    by_cases hz : C a * p ^ 2 = 0
    · rw [hz]; simp [hd]
    have ha' : 0 < a := ha.lt_of_ne (by rintro rfl; simp at hz)
    have hn : p ≠ 0 := by intro h; simp [h] at hz
    rw [natDegree_C_mul ha'.ne', natDegree_pow]
    refine ⟨even_two.mul_right _, Nat.mul_lt_mul_of_pos_left hp (by decide), ?_, .inr ?_⟩
    · intro t
      rw [eval_mul, eval_C, eval_pow]
      exact mul_nonneg ha (sq_nonneg _)
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
      exact mul_pos ha' (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hn))
  | add _ _ h₁ h₂ =>
    obtain ⟨p, rfl, hp, hpd, hpv, hpl⟩ := h₁
    obtain ⟨q, rfl, hq, hqd, hqv, hql⟩ := h₂
    obtain ⟨he, hl⟩ := even_add hp hq hpl hql
    refine ⟨p + q, map_add _ _ _, he, (natDegree_add_le _ _).trans_lt (max_lt hpd hqd), ?_, hl⟩
    intro t
    rw [eval_add]
    exact add_nonneg (hpv t) (hqv t)

end Kummer.RealClosure
