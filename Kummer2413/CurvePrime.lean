module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# A one-dimensional local section

The height argument in Lemma 2.3.7 of Kummer's thesis. A local map pulls fewer than
`dim B` equations in the maximal ideal of `A` back to equations vanishing on a
one-dimensional integral closed subscheme of `Spec B`.
-/

public section

open IsLocalRing

namespace Kummer

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The dimension of a prime quotient is the coheight of its defining point. -/
theorem dim_quotient_eq_coheight (q : PrimeSpectrum B) :
    ringKrullDim (B ⧸ q.asIdeal) = Order.coheight q := by
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso
    q.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus, Order.coheight_eq_krullDim_Ici]
  rfl

variable [IsNoetherianRing B] [IsLocalRing B]

/-- A nonmaximal prime of a Noetherian local ring lies below a prime of coheight one. -/
theorem exists_curve_prime_above (p : PrimeSpectrum B) (hp : p < ⊤) :
    ∃ q : PrimeSpectrum B, p ≤ q ∧ ringKrullDim (B ⧸ q.asIdeal) = 1 := by
  have hmono : StrictMono (PrimeSpectrum.asIdeal (R := B)) :=
    fun x y h ↦ (PrimeSpectrum.asIdeal_lt_asIdeal x y).mpr h
  have : WellFoundedGT (PrimeSpectrum B) := hmono.wellFoundedGT
  have hpos : (↑(1 : ℕ) : ℕ∞) ≤ Order.coheight p := by
    simpa using Order.coheight_add_one_le hp
  obtain ⟨q, hpq, hq⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun q : PrimeSpectrum B ↦ (↑(1 : ℕ) : ℕ∞) ≤ Order.coheight q) p hpos
  refine ⟨q, hpq, ?_⟩
  rw [dim_quotient_eq_coheight, Order.coheight_eq_coe_iff_maximal_le_coheight.mpr hq]
  simp

/-- Krull's height bound followed by the selection of a prime of coheight one. -/
theorem exists_curve_prime (J : Ideal B) (hJ : J ≤ maximalIdeal B)
    (hd : J.spanFinrank < ringKrullDim B) :
    ∃ Q : Ideal B, Q.IsPrime ∧ J ≤ Q ∧ ringKrullDim (B ⧸ Q) = 1 := by
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hJ
  have hht := J.height_le_spanRank_toENat_of_mem_minimalPrimes P hP
  rw [Submodule.FG.spanRank_eq_spanFinrank (IsNoetherian.noetherian J), map_natCast] at hht
  have hlt : P < maximalIdeal B := by
    refine lt_of_le_of_ne hPm fun heq ↦ ?_
    apply hd.not_ge
    rw [← maximalIdeal_height_eq_ringKrullDim, ← heq, ← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr hht
  obtain ⟨q, hpq, hq⟩ := exists_curve_prime_above ⟨P, hP.isPrime⟩ hlt
  exact ⟨q.asIdeal, q.isPrime, hP.1.2.trans hpq, hq⟩

/-- Local algebra step in Lemma 2.3.7. The ideal cutting out the target curve
can have at most `dim B - 1` generators. No flatness of the local map is needed. -/
theorem exists_curve_prime_over [IsNoetherianRing A] [IsLocalRing A]
    (φ : A →+* B) [IsLocalHom φ] (I : Ideal A) (hI : I ≤ maximalIdeal A)
    (hd : I.spanFinrank < ringKrullDim B) :
    ∃ Q : Ideal B, Q.IsPrime ∧ I.map φ ≤ Q ∧ ringKrullDim (B ⧸ Q) = 1 := by
  apply exists_curve_prime
  · exact (Ideal.map_mono hI).trans (map_maximalIdeal_le φ)
  · exact lt_of_le_of_lt (Nat.cast_le.mpr
      (Ideal.spanFinrank_map_le_of_fg φ (IsNoetherian.noetherian I))) hd

end Kummer
