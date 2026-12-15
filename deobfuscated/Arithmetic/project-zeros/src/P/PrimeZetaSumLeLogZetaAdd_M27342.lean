import Mathlib
import P.CubicSplittingHeightData_M33870
import P.SummableAbsNormNegRpow_M23285
import P.PrimeIdealZetaSumMono_M79085
import P.NonprimeNormZetaSumLe_M20776
import P.IdealCharacterSeriesSummable_M64436
import P.TwoLeAbsNormMaximalIdeal_M26184
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065
import P.TwoLeAbsNormMaximalIdeal_M13335

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace DedekindSeriesBounds

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain DedekindSeries

private noncomputable def prime_ideal_weight {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma height_one_weight_nonneg {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ prime_ideal_weight n v := by
  unfold prime_ideal_weight
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma prime_power_log_sum {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + prime_ideal_weight n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold prime_ideal_weight
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma degree_bound_eq_prime_sum {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    number_field_von_mangoldt K n = ∑ v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold number_field_von_mangoldt
  apply finsum_eq_sum_of_support_subset
  intro v wed_100
  rw [Function.mem_support] at wed_100
  obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at eva_108 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl eva_108

private lemma prime_count_eq_card {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    number_field_real_constant_3 K n = (((finite_height_one_of_abs_norm_le (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold number_field_real_constant_3
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma degree_bound_le_count_log_add_sum {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    number_field_von_mangoldt K n = number_field_real_constant_3 K n * Real.log n +
      ∑ v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset, prime_ideal_weight n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold number_field_von_mangoldt prime_ideal_weight
    simp
  rw [degree_bound_eq_prime_sum, Finset.sum_congr rfl (fun v _ => prime_power_log_sum n hn v),
    Finset.sum_add_distrib, prime_count_eq_card n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma log_mul_height_le_degree {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    number_field_real_constant_3 K n * Real.log n ≤ number_field_von_mangoldt K n := by
  rw [degree_bound_le_count_log_add_sum n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset) =>
    height_one_weight_nonneg n v)
  linarith

theorem prime_zeta_sum_le_log_zeta_add (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set b : ℕ → ℝ := fun n => number_field_von_mangoldt M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (number_field_von_mangoldt M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [DedekindSeries.dedekind_zeta_eq_exp_lseries (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have analytic_polynomial_condition_of_special_linear : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (number_field_degree_bound_nonneg n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le analytic_polynomial_condition_of_special_linear (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc number_field_von_mangoldt M n ≤ D * ArithmeticFunction.vonMangoldt n := field_degree_le_von_mangoldt n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := valuation_matches_extension.prime_ideal_zeta_sum_by_norm (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := analytic_polynomial_condition_of_special_linear 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := analytic_polynomial_condition_of_special_linear 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have exh_100 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hlo_102 := log_mul_height_le_degree (K := M) n
    unfold number_field_real_constant_3 at hlo_102
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ exh_100]
    exact hlo_102

end DedekindSeriesBounds

end two_operator_vanishing_principle

end Deduction_1
