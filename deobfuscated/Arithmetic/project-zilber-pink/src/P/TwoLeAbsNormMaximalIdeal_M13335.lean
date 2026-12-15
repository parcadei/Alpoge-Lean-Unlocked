import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindSeries

variable {K : Type*} [Field K] [NumberField K]

private lemma prime_power_norm_support_subset {M : Type*} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M)
    (n : ℕ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) ⊆
      ((finite_height_one_of_abs_norm_le (K := K) n).toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v wed_100
  rw [Function.mem_support] at wed_100
  obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · simp [h] at eva_108

private lemma two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hN⟩ := abs_norm_eq_prime_pow_1 v
  rw [hN]
  calc 2 ≤ p := hp.two_le
    _ ≤ p ^ f := Nat.le_self_pow (by omega) _

private lemma log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast (by have := two_le_abs_norm_maximal_ideal v; omega :
    1 ≤ Ideal.absNorm v.asIdeal))

private lemma tower_parameter_bounds (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      Real.log (Ideal.absNorm v.asIdeal) := by
  have h2 := two_le_abs_norm_maximal_ideal v
  have exh_100 := log_abs_norm_nonneg v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Nat.pow_right_injective h2 (ha.2.trans hb.2.symm)
  calc ((Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ 1 * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) exh_100
    _ = _ := one_mul _

theorem number_field_degree_bound_nonneg (n : ℕ) : 0 ≤ number_field_von_mangoldt K n := by
  unfold number_field_von_mangoldt
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact log_abs_norm_nonneg v
  · exact le_rfl

theorem field_degree_le_von_mangoldt (n : ℕ) :
    number_field_von_mangoldt K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  unfold number_field_von_mangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (prime_power_norm_support_subset (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  have house_zero_2 : ∀ v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset,
      v ∉ (finite_height_one_of_abs_norm_le (K := K) n).toFinset.filter
        (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k)) →
      (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    intro v wed_100 h_mem_1658
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply h_mem_1658
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨wed_100, k, hk, h⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _) house_zero_2]
  rcases ((finite_height_one_of_abs_norm_le (K := K) n).toFinset.filter
      (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k))).eq_empty_or_nonempty
    with hS | ⟨v0, height_cons_one_le_sum⟩
  · rw [hS, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨com_109, matrix_comparison_of_local_data, h_arg_6758⟩ := Finset.mem_image.mp (Finset.mem_filter.mp height_cons_one_le_sum).2
  rw [Finset.mem_Icc] at matrix_comparison_of_local_data
  obtain ⟨p, f, hp, hf, hN⟩ := abs_norm_eq_prime_pow_1 v0
  have hn : n = p ^ (f * com_109) := by rw [← h_arg_6758, hN, pow_mul]
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_ne_zero (by omega) (by omega)),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hΛ]
  refine (Finset.sum_le_sum fun v _ => tower_parameter_bounds v n).trans (sum_log_norm_le p hp _ ?_)
  intro v wed_100
  obtain ⟨k, hk, h_loc_4643⟩ := Finset.mem_image.mp (Finset.mem_filter.mp wed_100).2
  rw [Finset.mem_Icc] at hk
  have hd : Ideal.absNorm v.asIdeal ∣ n := by
    rw [← h_loc_4643]; exact dvd_pow_self _ (by omega)
  rw [hn] at hd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h2 := two_le_abs_norm_maximal_ideal v
  have mul_vec_mem_kernel : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at h2
    omega
  rw [hi]
  exact dvd_pow_self p mul_vec_mem_kernel

end DedekindSeries

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

theorem norm_ideal_character_coefficient_le (c : IdealCharacterData K) (n : ℕ) :
    ‖c.ideal_character_coefficient n‖ ≤ DedekindSeries.number_field_von_mangoldt K n := by
  classical
  unfold ideal_character_coefficient DedekindSeries.number_field_von_mangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (DedekindSeries.prime_power_norm_support_subset
      (fun v k => c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (DedekindSeries.prime_power_norm_support_subset (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have exh_100 := DedekindSeries.log_abs_norm_nonneg v
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg exh_100]
    exact mul_le_of_le_one_left exh_100 (pow_le_one₀ (norm_nonneg _) (c.norm_le_one _))
  · simp

theorem dedekind_coefficient_eq_degree_bound (n : ℕ) : (tendsto_of_flat_valuation_transfer K).ideal_character_coefficient n = DedekindSeries.number_field_von_mangoldt K n := by
  classical
  unfold ideal_character_coefficient DedekindSeries.number_field_von_mangoldt
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (tendsto_of_flat_valuation_transfer K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (DedekindSeries.prime_power_norm_support_subset
      (fun v k => (tendsto_of_flat_valuation_transfer K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (DedekindSeries.prime_power_norm_support_subset (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · show (1 : ℂ) ^ k * _ = _
    rw [one_pow, one_mul]
  · simp

end IdealCharacterData

end Deduction_1
