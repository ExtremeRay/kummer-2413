module
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial
namespace Kummer
universe u

/-!
# Maximal ordered extensions

Use Zorn's lemma on subfields of an algebraic closure, each equipped with
a preordering. At a maximal pair the preordering is a total ordering,
and no irreducible polynomial can be used to extend that ordering further.
-/

namespace RealClosure
noncomputable section

/-- An irreducible polynomial whose simple extension carries a preordering
extending the given order must have a root already. -/
def MaxOrdered (F : Type u) [Field F] [LinearOrder F] : Prop :=
  ∀ (f : F[X]), Irreducible f → ∀ P : Subsemiring (AdjoinRoot f), P.IsPreordering →
    (∀ a : F, 0 ≤ a → AdjoinRoot.of f a ∈ P) → ∃ a : F, f.IsRoot a

variable {Ω F : Type u} [Field Ω] [Field F]

private def pairs (Ω : Type u) [Field Ω] : Set (Subfield Ω × Subsemiring Ω) :=
  {p | (∀ z ∈ p.2, z ∈ p.1) ∧ (∀ z ∈ p.1, z ^ 2 ∈ p.2) ∧ -1 ∉ p.2}

private lemma image_pair (i : F →+* Ω) (P : Subsemiring F) (hp : P.IsPreordering) :
    (i.fieldRange, P.map i) ∈ pairs Ω := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro z ⟨x, rfl⟩
    exact ⟨x ^ 2, hp.pow_two_mem x, map_pow i x _⟩
  · rintro ⟨x, hx, he⟩
    have h : x = -1 := i.injective (by simpa using he)
    exact hp.neg_one_notMem (h ▸ hx)

private lemma exists_pair (p : Subfield Ω × Subsemiring Ω) (hp : p ∈ pairs Ω) :
    ∃ m, p ≤ m ∧ Maximal (· ∈ pairs Ω) m := by
  refine zorn_le_nonempty₀ (pairs Ω) ?_ p hp
  intro c hc hch b hb
  have : Nonempty c := ⟨⟨b, hb⟩⟩
  let A (i : c) := i.val.1
  let P (i : c) := i.val.2
  have dA : Directed (· ≤ ·) A := by
    intro i j
    rcases hch.total i.property j.property with h | h
    · exact ⟨j, h.1, le_rfl⟩
    · exact ⟨i, le_rfl, h.1⟩
  have dP : Directed (· ≤ ·) P := by
    intro i j
    rcases hch.total i.property j.property with h | h
    · exact ⟨j, h.2, le_rfl⟩
    · exact ⟨i, le_rfl, h.2⟩
  refine ⟨(⨆ i, A i, ⨆ i, P i), ⟨?_, ?_, ?_⟩, fun z hz ↦
    ⟨le_iSup A ⟨z, hz⟩, le_iSup P ⟨z, hz⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := (Subsemiring.mem_iSup_of_directed dP).mp hz
    exact (Subfield.mem_iSup_of_directed dA).mpr ⟨i, (hc i.property).1 z hi⟩
  · intro z hz
    obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed dA).mp hz
    exact (Subsemiring.mem_iSup_of_directed dP).mpr ⟨i, (hc i.property).2.1 z hi⟩
  · intro hz
    obtain ⟨i, hi⟩ := (Subsemiring.mem_iSup_of_directed dP).mp hz
    exact (hc i.property).2.2 hi

private def plus (P : Subsemiring F) (x : F) (hx : x^2 ∈ P) : Subsemiring F where
  carrier := {z | ∃ a ∈ P, ∃ b ∈ P, z = a + b*x}
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, add_mem ha hc, _, add_mem hb hd, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) hx),
      _, add_mem (mul_mem ha hd) (mul_mem hb hc), by ring⟩

private lemma is_total {A : Subfield Ω} {P : Subsemiring Ω}
    (hm : Maximal (· ∈ pairs Ω) (A, P)) (x : A) : (x : Ω) ∈ P ∨ -(x : Ω) ∈ P := by
  have hp := hm.1
  let Q := plus P x (hp.2.1 _ x.property)
  by_cases hn : -1 ∈ Q
  · obtain ⟨a, ha, b, hb, he⟩ := hn
    have hb' : b ≠ 0 := by
      rintro rfl
      simp only [zero_mul, add_zero] at he
      exact hp.2.2 (he.symm ▸ ha)
    have hbinv : b⁻¹ ∈ P := by
      have ht := mul_mem hb (hp.2.1 _ (A.inv_mem (hp.1 _ hb)))
      simpa [sq, ← mul_assoc, hb'] using ht
    right
    have he' : (1 + a) * b⁻¹ = -(x : Ω) := by
      rw [← div_eq_mul_inv, div_eq_iff hb']
      linear_combination -he
    exact he' ▸ mul_mem (add_mem (one_mem _) ha) hbinv
  · have hPQ : P ≤ Q := fun a ha ↦ ⟨a, ha, 0, zero_mem _, by simp⟩
    have hQ : (A, Q) ∈ pairs Ω := by
      refine ⟨?_, fun z hz ↦ hPQ (hp.2.1 _ hz), hn⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact A.add_mem (hp.1 _ ha) (A.mul_mem (hp.1 _ hb) x.property)
    exact .inl ((hm.2 hQ ⟨le_rfl, hPQ⟩).2
      (show (x : Ω) ∈ Q from ⟨0, zero_mem _, 1, one_mem _, by simp⟩))


private lemma maximal_closed [IsAlgClosed Ω] {A : Subfield Ω} {P : Subsemiring Ω}
    (hm : Maximal (· ∈ pairs Ω) (A, P)) [LinearOrder A]
    (hp : ∀ a : A, (a : Ω) ∈ P → 0 ≤ a) : MaxOrdered A := by
  intro f hf Q hq hpos
  have : Fact (Irreducible f) := ⟨hf⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f
    (by rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast hf.natDegree_pos.ne')
  rw [aeval_def] at hx
  let j := AdjoinRoot.lift (algebraMap A Ω) x hx
  have hj : ∀ y : A, j (AdjoinRoot.of f y) = (y : Ω) := fun y ↦ AdjoinRoot.lift_of hx
  have hl : (A, P) ≤ (j.fieldRange, Q.map j) := by
    refine ⟨fun z hz ↦ ⟨_, hj ⟨z, hz⟩⟩, ?_⟩
    intro z hz
    let a : A := ⟨z, hm.1.1 _ hz⟩
    exact ⟨_, hpos a (hp a hz), hj a⟩
  have hmem : x ∈ A :=
    (hm.2 (image_pair j Q hq) hl).1 (show x ∈ j.fieldRange from
      ⟨AdjoinRoot.root f, AdjoinRoot.lift_root hx⟩)
  exact ⟨⟨x, hmem⟩, isRoot_of_aeval_algebraMap_eq_zero (S := Ω) hx⟩

theorem maximal_extension (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (S : Type u) (_ : Field S) (_ : LinearOrder S) (_ : IsStrictOrderedRing S)
      (ι : K →+* S), StrictMono ι ∧ MaxOrdered S := by
  classical
  let Ω := AlgebraicClosure K
  let k := algebraMap K Ω
  have hk : (Subsemiring.nonneg K).IsPreordering := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact mul_self_nonneg x
    · exact not_le.mpr neg_one_lt_zero
  obtain ⟨⟨A, P⟩, hle, hm⟩ := exists_pair _ (image_pair k _ hk)
  let Q := P.comap A.subtype
  have hQ : Q.IsPreordering := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact show (x : Ω) * (x : Ω) ∈ P from by
        rw [← sq]
        exact hm.1.2.1 _ x.property
    · exact hm.1.2.2
  have hs : Q.IsSpanning := Subsemiring.isSpanning_def.mpr (is_total hm)
  let : LinearOrder A := LinearOrder.ofAddSubmonoid hQ.isPointed hs
  have : IsOrderedRing A := IsOrderedRing.ofSubsemiring (S := Q) hQ.isPointed
  have hpos : ∀ a : A, (a : Ω) ∈ P → 0 ≤ a := by
    intro a ha
    change a - 0 ∈ Q
    rw [sub_zero]
    exact ha
  let e := k.codRestrict A (fun x ↦ hle.1 (show k x ∈ k.fieldRange from ⟨x, rfl⟩))
  refine ⟨A, inferInstance, inferInstance, inferInstance, e, ?_, maximal_closed hm hpos⟩
  intro x y h
  refine lt_of_le_of_ne ?_ (e.injective.ne h.ne)
  apply sub_nonneg.mp
  rw [← map_sub]
  exact hpos _ (hle.2 (show k (y-x) ∈ (Subsemiring.nonneg K).map k from
    ⟨_, sub_nonneg.mpr h.le, rfl⟩))

end
end RealClosure
end Kummer
