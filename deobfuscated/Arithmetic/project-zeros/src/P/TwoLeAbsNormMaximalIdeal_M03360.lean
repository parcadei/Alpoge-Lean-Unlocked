import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def local_series_coefficient (c : IdealCharacterData K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem norm_local_euler_term_lt_one (c : IdealCharacterData K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := two_le_abs_norm_maximal_ideal v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem euler_factor_ne_zero_1 (c : IdealCharacterData K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := norm_local_euler_term_lt_one c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem prime_power_series_term (c : IdealCharacterData K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (local_series_coefficient c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := two_le_abs_norm_maximal_ideal v
  rw [LSeries.term_def₀ (by simp [local_series_coefficient])]
  rcases k with _ | m
  · simp [local_series_coefficient]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have exh_100 : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [local_series_coefficient, hsum, exh_100, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem local_series_eq_neg_log (c : IdealCharacterData K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (local_series_coefficient c v) s ∧
      LSeries (local_series_coefficient c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := two_le_abs_norm_maximal_ideal v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (local_series_coefficient c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [local_series_coefficient]), local_series_coefficient, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (local_series_coefficient c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (prime_power_series_term c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (norm_local_euler_term_lt_one c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem restricted_ideal_coefficient_formula (c : IdealCharacterData K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.ideal_character_coefficient n / (Real.log n : ℂ)) =
      ∑ v ∈ P, local_series_coefficient c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v wed_100 ↦ ?_
    obtain ⟨ℓ, h_arg_1229, h_ne_zero_144⟩ := (hP v).1 wed_100
    rw [local_series_coefficient, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have val_151 := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow h_ne_zero_144 (by omega)) (H ℓ h_arg_1229)
  · push Not at H
    obtain ⟨ℓ, h_arg_1229, h_arg_5872⟩ := H
    rw [IdealCharacterData.ideal_character_coefficient, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v wed_100
    rw [Function.mem_support] at wed_100
    obtain ⟨k, hk, matrix_comparison_of_local_data⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
    have analytic_bound_of_normalizer_reduction : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact matrix_comparison_of_local_data (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, analytic_bound_of_normalizer_reduction]; exact h_arg_5872
    have mul_map_div_of_fixed : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ h_arg_1229) hp).1
        ((hT ℓ h_arg_1229).dvd_of_dvd_pow ((hT ℓ h_arg_1229).dvd_of_dvd_pow h1))
    refine ⟨ℓ, h_arg_1229, ?_⟩
    rw [hpf, mul_map_div_of_fixed]
    exact dvd_pow_self p hf.ne'

private theorem summable_ideal_coeff_div_log (c : IdealCharacterData K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.ideal_character_coefficient n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.ideal_character_coefficient s n‖ :=
    summable_norm_iff.mpr (c.ideal_character_series_summable hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have form_nonneg_of_mem : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero form_nonneg_of_mem, LSeries.term_of_ne_zero form_nonneg_of_mem]
    have h_lt_110 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have exc_100 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.ideal_character_coefficient n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.ideal_character_coefficient n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg h_lt_110.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) exc_100) (norm_nonneg _)

theorem restricted_series_eq_exp (c : IdealCharacterData K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.ideal_character_series_1 s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_character_coefficient n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, h_arg_1229, h_ne_zero_144⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, h_arg_1229, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
    have mul_map_div_of_fixed : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ h_arg_1229) hp).1
      ((hT ℓ h_arg_1229).dvd_of_dvd_pow (hpf ▸ h_ne_zero_144))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [mul_map_div_of_fixed]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with h_loc_20177
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [h_loc_20177, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have tan_101 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := two_le_abs_norm_maximal_ideal v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl tan_101)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ euler_factor_ne_zero_1 c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.character_series_eq_exp hs]
    have bracket_cartan_lowering := summable_ideal_coeff_div_log c s hs
    have h_mem_373 : ∀ v ∈ P, LSeriesSummable (local_series_coefficient c v) s :=
      fun v _ ↦ (local_series_eq_neg_log c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, local_series_coefficient c v) s := LSeriesSummable.sum h_mem_373
    have hfg : (fun n ↦ c.ideal_character_coefficient n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_character_coefficient n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, local_series_coefficient c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← restricted_ideal_coefficient_formula c T hT P hP n]
      split_ifs <;> simp
    have h_le_396 : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_character_coefficient n / (Real.log n : ℂ) else 0) s := by
      have := bracket_cartan_lowering.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add h_le_396 hrS, LSeries_sum h_mem_373, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (local_series_coefficient c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(local_series_eq_neg_log c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (euler_factor_ne_zero_1 c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (euler_factor_ne_zero_1 c v s hs0), mul_one]

end

end Deduction_1.IdealSeries
