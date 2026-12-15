module

public import P.LeSuccIterateOfAbsLe_M19124
public import P.LocalExponentSumSubCorrection_M52190
public import P.UltrascaleProfileEstimate_M07908
public import P.ExistsUniformPrimeGrowthBound_M32319
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem pow_le_rpow_inv_of_mul_le {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem exists_prime_of_log_indices {T η ε : ℝ} {kl linear_approximation_filter : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (exists_compatible_local_transform : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have congruent_one_pow : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have h_loc_9560 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg congruent_one_pow
  have h1 : (linear_approximation_filter : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_loc_5194 hη.le)
    rw [← h_loc_10353] at hc
    calc (linear_approximation_filter : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_loc_9560 hη.le)
    rw [← exists_compatible_local_transform] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + linear_approximation_filter : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have h_le_3087 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have h_loc_11664 : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have hlo_139 : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have hlo_156 : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, h_loc_11664, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_loc_13060 := inv_pos.2 hε
  calc Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem finite_measure_scale_bounds_antitone {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : FiniteMeasureScaleBounds c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, h_le_8613, -, -, -, -, -⟩ := id hW
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hc)), hτ⟩, AdmissibleScale.finite_ball_condition_of_le hW pol_110 hc⟩,
    (pow_le_pow_right₀ h_mem_2083 hc).trans hG⟩

theorem exists_ball_interval_threshold (hH : com_125.galois_field_measure_condition) : ∃ tot_100 : ℕ, ∀ c : ℕ, tot_100 ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl linear_approximation_filter m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, com_125.nonnegative_function_family_bound m a → g.is_ball_bound a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i) →
      ∃ ζ : ResidueCellEstimate w sc q a, prime_power_residue_family_condition.ResidueMomentBounds ζ := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound hH
  refine ⟨tot_100, fun c hc w sc g hR hG ε i₀ kl linear_approximation_filter m hε hε' hη h_loc_15521 h_ne_zero_857 hK h_loc_10353 exists_compatible_local_transform hm q _ hq hlq a ha harnack_imaginary_part h_mem_1067 h_mem_156 =>
    ?_⟩
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  obtain ⟨hR', hG'⟩ := finite_measure_scale_bounds_antitone hR hG hc
  obtain ⟨q₀, hq₀, h_loc_1367, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := exists_prime_of_log_indices sc.hundred_le_thirtieth_power g.inv_sq_pos hη hε hε' h_loc_10353 exists_compatible_local_transform
  have hLK : i₀ - kl + (kl + linear_approximation_filter) = i₀ + linear_approximation_filter := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (h_loc_1367.trans h_loc_15521) (i₀ - kl) (kl + linear_approximation_filter) (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad a m hm ha h_mem_1067 harnack_imaginary_part
    (by rw [hLK]; exact h_mem_156) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ tot_100 ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_1367 m) (pow_le_pow_right₀ pol_110 hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem exists_admissible_power_estimate (hH : com_125.galois_field_measure_condition) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, com_125.nonnegative_function_family_bound m b → g.is_ball_bound b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.InvariantPairApproximation sc Q b) := by
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ height_bound_scaled_monomial m hm b hb h_mem_1067 hb1 Q _ h_loc_8283 h_le_947 => ?_⟩
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  obtain ⟨-, -, h_le_8613, -, -, -, -, -⟩ := id hW
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have hW' : AdmissibleScale cF sc g sc.T := AdmissibleScale.finite_ball_condition_of_le hW pol_110 hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_mem_2083 hc).trans hG
  obtain ⟨analytic_polynomial_condition_of_special_linear, h_le_1937, h_loc_6206, admissible_forms_criterion⟩ := id hb
  have h_loc_20469 : com_125.nonnegative_function_family_bound sc.n b := ⟨analytic_polynomial_condition_of_special_linear, h_le_1937, h_loc_6206, fun j hj => admissible_forms_criterion j (hm.trans hj)⟩
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P hP).2
  have h_le_1486 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := height_bound_scaled_monomial
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 h_loc_8283
      _ = Q := Real.exp_log h_ne_zero_368
  have h_loc_2990 : Real.log Q ≤ sc.T := by
    refine h_le_947.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q h_loc_20469 h_mem_1067 hb1 h_le_1486 h_loc_2990

def finite_ball_condition (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, com_125.nonnegative_function_family_bound m a → g.is_ball_bound a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.InvariantPairApproximation sc Q a)) ∧ ∃ ζ : ResidueCellEstimate w sc q a, prime_power_residue_family_condition.ResidueMomentBounds ζ

theorem exists_finite_ball_power_estimate (hH : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g → AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (Θ ε : ℝ) (i₀ kl linear_approximation_filter m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → finite_ball_condition w sc g i₀ kl linear_approximation_filter m q := by
  obtain ⟨tot_100, hC⟩ := exists_ball_interval_threshold hH
  refine ⟨tot_100, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := exists_admissible_power_estimate hH ce
  refine ⟨max (max tot_100 cF) 4000, fun c hc w sc g hR hW hG he h_loc_22471 Θ ε i₀ kl linear_approximation_filter m hΘ theta_pow_le_scale_1 h_loc_24771 hε hε' h_le_7869 hη h_ne_zero_857 hK
    h_loc_10353 exists_compatible_local_transform hm q _ hq hlq => ?_⟩
  intro b hb h_mem_1067 hb1 h_mem_156
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hlo_110 : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  obtain ⟨-, -, h_le_8613, hlo, -, -, -, -⟩ := id hW
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_6472 : sc.lo ≤ sc.Y := ((sc.exists_computable_growth_exponent P hP).1).trans (sc.exists_computable_growth_exponent P hP).2
  have h_le_6454 : 1 ≤ sc.Y := ((one_le_pow₀ h_mem_2083).trans hlo).trans h_le_6472
  have h_mem_1528 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.one_le_parameter
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := pow_le_rpow_inv_of_mul_le (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) theta_pow_le_scale_1 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_loc_13118 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos h_mem_1528 _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_loc_24771
  have height_bound_scaled_monomial : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans h_le_6472).trans (le_self_pow₀ h_le_6454 (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul h_loc_13118 (h1.trans h_loc_13118) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have h_loc_15521 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have analytic_polynomial_condition_13 : (g.β * sc.T) ^ tot_100 ≤ sc.G := (pow_le_pow_right₀ h_mem_2083 h_loc_19548).trans hG
  have h_loc_1915 : (10 / ε) ^ m * sc.T ^ tot_100 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 h_loc_19548) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 height_bound_scaled_monomial m hm b hb h_mem_1067 hb1,
    hC tot_100 le_rfl w sc g hR analytic_polynomial_condition_13 ε i₀ kl linear_approximation_filter m hε hε' hη h_loc_15521 h_ne_zero_857 hK h_loc_10353 exists_compatible_local_transform hm q h_loc_1915 hlq b hb h_mem_1067 hb1 h_mem_156⟩

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
