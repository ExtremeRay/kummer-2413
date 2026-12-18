module

public import Kummer2413.DimensionLower
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Local dimension at closed points of affine integral varieties

Noether normalization gives an integral extension of a polynomial ring.
Going down applies since that ring is integrally closed, so a maximal ideal
has height at least the height of its contraction.
-/

public section

namespace Kummer

universe u

variable (R : Type u) [Field R]

/-- Every closed point of affine space has the dimension of the ambient space. -/
theorem mvPolynomial_dim_le_height_of_isMaximal {ι : Type*} [Finite ι]
    (m : Ideal (MvPolynomial ι R)) [m.IsMaximal] :
    ringKrullDim (MvPolynomial ι R) ≤ m.height := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let f := (MvPolynomial.renameEquiv R e.symm).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv f, ← f.height_map m]
    have := Ideal.map_isMaximal_of_equiv (p := m) f
    exact ih _
  | h_empty =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv R _),
      ringKrullDim_eq_zero_of_field]
    exact WithBot.coe_le_coe.mpr (bot_le : (⊥ : ℕ∞) ≤ _)
  | @h_option ι _ ih =>
    let e := (MvPolynomial.optionEquivLeft R ι).toRingEquiv
    let M := m.map e.toRingHom
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (M.under (MvPolynomial ι R)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    rw [ringKrullDim_eq_of_ringEquiv e, ← e.height_map m,
      Polynomial.ringKrullDim_of_isNoetherianRing]
    change _ ≤ (M.height : WithBot ℕ∞)
    rw [Polynomial.height_eq_height_add_one (M.under (MvPolynomial ι R)) M,
      WithBot.coe_add, WithBot.coe_one]
    exact add_le_add_left (ih _) _

/-- The local dimension of an affine domain of finite type over a field at a
closed point is at least its dimension. The reverse bound holds in any ring. -/
theorem ringKrullDim_le_height_of_isMaximal {A : Type u} [CommRing A] [IsDomain A]
    [Algebra R A] [Algebra.FiniteType R A] (m : Ideal A) [m.IsMaximal] :
    ringKrullDim A ≤ m.height := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg R A
  let P := MvPolynomial (Fin n) R
  let := f.toRingHom.toAlgebra
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : Algebra.IsIntegral P A := ⟨hi⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : IsIntegrallyClosed P := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : (m.under P).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  refine (ringKrullDim_le_of_integral (A := P)).trans
    ((mvPolynomial_dim_le_height_of_isMaximal R (m.under P)).trans ?_)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under P) m]
  exact WithBot.coe_le_coe.mpr le_self_add

end Kummer
