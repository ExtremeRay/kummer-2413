module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trace inequalities for the local argument

Over an ordered field containing all conjugates, the trace of a square is a
sum of squares. Applying this to x / (t + x²) gives a bound for positive t.
-/

public section

open Algebra

namespace Kummer

universe u

theorem order_of_realClosed (R : Type u) [Field R] [IsRealClosed R] :
    ∃ (_ : LinearOrder R), IsStrictOrderedRing R := by
  classical
  have hp := Subsemiring.IsPreordering.sumSq R
  have hs : (Subsemiring.sumSq R).toAddSubmonoid.IsSpanning := by
    intro x
    exact (IsRealClosed.isSquare_or_isSquare_neg x).imp
      hp.mem_of_isSquare hp.mem_of_isSquare
  let _ : LinearOrder R := LinearOrder.ofAddSubmonoid hp.isPointed hs
  have : IsOrderedRing R := IsOrderedRing.ofSubsemiring hp.isPointed
  exact ⟨inferInstance, inferInstance⟩

variable {K L S : Type u} [Field K] [Field L] [Field S] [Algebra K L] [Algebra K S]
  [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder S] [IsStrictOrderedRing S]
  [FiniteDimensional K L]

/-- Images of an element under all embeddings in the algebraic closure, written
with values in the ordered subfield. -/
theorem trace_square_as_sum (z : L) (s : (L →ₐ[K] AlgebraicClosure S) → S)
    (hs : ∀ σ, algebraMap S (AlgebraicClosure S) (s σ) = σ z) :
    algebraMap K S (trace K L (z ^ 2)) = ∑ σ, s σ ^ 2 := by
  apply (algebraMap S (AlgebraicClosure S)).injective
  rw [← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_pow, map_pow, hs]

/-- The trace is nonnegative, and bounds the square of each conjugate. -/
theorem trace_square_bounds (hord : StrictMono (algebraMap K S)) (z : L)
    (hall : ∀ σ : L →ₐ[K] AlgebraicClosure S,
      ∃ s : S, algebraMap S (AlgebraicClosure S) s = σ z) :
    0 ≤ trace K L (z ^ 2) ∧ ∀ σ : L →ₐ[K] AlgebraicClosure S,
      ∃ s : S, algebraMap S (AlgebraicClosure S) s = σ z ∧
        s ^ 2 ≤ algebraMap K S (trace K L (z ^ 2)) := by
  choose s hs using hall
  rw [← hord.le_iff_le, map_zero, trace_square_as_sum z s hs]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun σ ↦ ⟨s σ, hs σ, ?_⟩⟩
  exact Finset.single_le_sum (f := fun i ↦ s i ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ σ)

/-- The elementary estimate needed for the trace bound. -/
theorem resolvent_bound {t : S} (ht : 0 < t) (s : S) :
    t * (s / (t + s ^ 2)) ^ 2 ≤ 1 := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  nlinarith [sq_nonneg t, sq_nonneg (s ^ 2), mul_nonneg ht.le (sq_nonneg s)]

/-- Bound the trace when the parameter is positive. We also obtain the
nonvanishing of the denominator without an ordering on the extension field. -/
theorem trace_resolvent_bounds (hord : StrictMono (algebraMap K S)) (t : K) (ht : 0 < t)
    (x : L) (hall : ∀ σ : L →ₐ[K] AlgebraicClosure S,
      ∃ s : S, algebraMap S (AlgebraicClosure S) s = σ x) :
    algebraMap K L t + x ^ 2 ≠ 0 ∧
      ∃ n : ℕ, t * trace K L ((x / (algebraMap K L t + x ^ 2)) ^ 2) ≤ n := by
  choose s hs using hall
  let a := algebraMap K S t
  have ha : 0 < a := (map_zero (algebraMap K S)) ▸ hord ht
  have hden (σ : L →ₐ[K] AlgebraicClosure S) :
      algebraMap S (AlgebraicClosure S) (a + s σ ^ 2) = σ (algebraMap K L t + x ^ 2) := by
    rw [map_add, map_add, map_pow, map_pow, hs, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K S (AlgebraicClosure S)]
  constructor
  · intro h
    let σ : L →ₐ[K] AlgebraicClosure S := IsAlgClosed.lift
    have he := hden σ
    rw [h, map_zero] at he
    exact (add_pos_of_pos_of_nonneg ha (sq_nonneg _)).ne'
      ((algebraMap S (AlgebraicClosure S)).injective (he.trans (map_zero _).symm))
  let r := fun σ ↦ s σ / (a + s σ ^ 2)
  have hr (σ : L →ₐ[K] AlgebraicClosure S) :
      algebraMap S (AlgebraicClosure S) (r σ) = σ (x / (algebraMap K L t + x ^ 2)) := by
    unfold r
    rw [map_div₀, map_div₀, hs, hden]
  refine ⟨Fintype.card (L →ₐ[K] AlgebraicClosure S), ?_⟩
  rw [← hord.le_iff_le, map_mul, trace_square_as_sum _ r hr, Finset.mul_sum, map_natCast]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ resolvent_bound ha (s i))

end Kummer
