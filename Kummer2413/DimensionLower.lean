module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension under a dominant morphism of affine varieties

Noether normalization reduces the comparison for arbitrary finite-type algebras
to the case of a polynomial subalgebra in a finite-type domain.
-/

public section

namespace Kummer

universe u

variable {R A B : Type u} [Field R] [CommRing A] [CommRing B]

/-- Incomparability contracts strict chains to strict chains. -/
theorem ringKrullDim_le_of_integral [Algebra A B] [Algebra.IsIntegral A B] :
    ringKrullDim B ≤ ringKrullDim A := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under (R := A) (show p.asIdeal < q.asIdeal from hpq)

/-- Lying-over and going-up lift chains from a subring to an integral extension. -/
theorem ringKrullDim_le_of_integral_injective [Algebra A B] [Algebra.IsIntegral A B]
    (h : Function.Injective (algebraMap A B)) : ringKrullDim A ≤ ringKrullDim B := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro l
  have hker : Ideal.under A (⊥ : Ideal B) ≤ l.head.asIdeal := by
    change Ideal.comap (algebraMap A B) ⊥ ≤ _
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le
  obtain ⟨P, _, hP, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal _ hker
  have : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
  obtain ⟨L, hl, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact le_iSup_of_le L (by rw [hl])

variable [Algebra R A] [Algebra R B]

/-- A polynomial subalgebra bounds the dimension of an affine domain from below. -/
theorem ringKrullDim_ge_of_polynomial_subalgebra [IsDomain B] [Algebra.FiniteType R B]
    {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] B) (hf : Function.Injective f) :
    (n : WithBot ℕ∞) ≤ ringKrullDim B := by
  obtain ⟨m, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg R B
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin m) R) B := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin m) R) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : IsScalarTower R (MvPolynomial (Fin m) R) B :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have hnm := trdeg_le_of_injective f hf
  rw [← trdeg_add_eq R (MvPolynomial (Fin m) R) (A := B), trdeg_eq_zero (A := B), add_zero,
    MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at hnm
  have hle : n ≤ m := by simpa using hnm
  refine le_trans (b := ringKrullDim (MvPolynomial (Fin m) R)) ?_
    (ringKrullDim_le_of_integral_injective hg)
  simpa [ringKrullDim_eq_zero_of_field] using hle

/-- An injective map of finitely generated algebras over a field cannot decrease
Krull dimension. Neither ring is required to be a domain. -/
theorem ringKrullDim_le_of_injective [Algebra.FiniteType R A] [Algebra.FiniteType R B]
    (φ : A →ₐ[R] B) (hφ : Function.Injective φ) : ringKrullDim A ≤ ringKrullDim B := by
  nontriviality A
  obtain ⟨n, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg R A
  have hdim : ringKrullDim A ≤ n := by
    let := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin n) R) A := ⟨hi⟩
    simpa [ringKrullDim_eq_zero_of_field] using
      (ringKrullDim_le_of_integral (A := MvPolynomial (Fin n) R) (B := A))
  let f := φ.comp g
  have hinj : Function.Injective f.toRingHom := hφ.comp hg
  have hker := (RingHom.injective_iff_ker_eq_bot _).mp hinj
  obtain ⟨P, _, hP, hP'⟩ := Ideal.exists_ideal_comap_le_prime (⊥ : Ideal (MvPolynomial (Fin n) R))
    (⊥ : Ideal B) (f := f.toRingHom) (by rw [← RingHom.ker_eq_comap_bot, hker])
  let f' := (Ideal.Quotient.mkₐ R P).comp f
  have h' : Function.Injective f' := by
    change Function.Injective ((Ideal.Quotient.mk P).comp f.toRingHom)
    rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, Ideal.mk_ker]
    exact bot_unique hP'
  exact hdim.trans ((ringKrullDim_ge_of_polynomial_subalgebra f' h').trans
    (ringKrullDim_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective))

end Kummer
