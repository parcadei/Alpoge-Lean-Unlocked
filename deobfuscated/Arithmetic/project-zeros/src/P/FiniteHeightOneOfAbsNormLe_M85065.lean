import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindSeries

variable {K : Type*} [Field K] [NumberField K]

theorem finite_height_one_of_abs_norm_le (B : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ B}.Finite := by
  exact Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B

theorem abs_norm_eq_prime_pow_1 (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ Ideal.absNorm v.asIdeal = p ^ f := by
  classical
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have eva_108 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 K ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp eva_108
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨n, hp, hn⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), n, hp, n.pos, ?_⟩
  rw [← hn, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

theorem sum_log_norm_le (p : ℕ) (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, p ∣ Ideal.absNorm v.asIdeal) :
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Module.finrank ℚ K * Real.log p := by
  classical
  have hmem : ∀ v ∈ S, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    intro v wed_100
    obtain ⟨q, f, hq, hf, he⟩ := abs_norm_eq_prime_pow_1 v
    have h_loc_17015 : p ∣ q ^ f := he ▸ hS v wed_100
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h_loc_17015)
    subst hpq
    have h := Ideal.absNorm_mem v.asIdeal
    rw [he, Nat.cast_pow] at h
    exact v.isPrime.mem_of_pow_mem f h
  have hdvd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {((p : ℕ) : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v _ w _ hvw
      have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal (fun h => hvw (HeightOneSpectrum.ext h))
    · intro v wed_100
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hmem v wed_100))
  have hN := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hN
  have hle : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℚ K :=
    Nat.le_of_dvd (pow_pos hp.pos _) hN
  have hpos : ∀ v ∈ S, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [← Real.log_prod (fun v wed_100 => (hpos v wed_100).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos hpos)
  exact_mod_cast hle

end DedekindSeries

end Deduction_1
