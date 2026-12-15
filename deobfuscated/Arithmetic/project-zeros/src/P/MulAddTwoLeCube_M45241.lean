module
public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.ExistsUniformWeightPowerBound_M38826
public import P.BallWeightOnCell_M43044
public import P.ExistsLogarithmicScaleExponent_M90802
public import P.UltrascalePowerBoundsMono_M20950
public import P.UltrascaleProfileEstimate_M07908
public import P.AdmissibleScaleOfLe_M09968

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.MeasurableBaseSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem mul_add_two_le_cube {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem linear_factor_le_pow {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk h_le_3767
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem pow_le_small_rpow {Θ T : ℝ} (hΘ : 1 ≤ Θ) (adj_101 : 0 < T) {k c : ℕ} (h_cont_126 : 1000 * k ≤ c) (hme_102 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hme_102

theorem log_product_le {T T' Θ : ℝ} {e m : ℕ} (adj_101 : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (h_loc_10017 : (m : ℝ) ≤ Θ)
    (h_loc_3903 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have h_le_2791 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have h_le_3767 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) h_loc_10017
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul h_loc_10017 h_le_2791 (Real.log_nonneg (by norm_num)) h_le_3767
  push_cast
  linarith

theorem log_ceil_max_le {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (h_le_7367 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (h_le_7457 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (hlo_102 : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_9783 : 0 ≤ (k : ℝ) * Θ := mul_nonneg matrix_comparison_of_local_data h_le_3767
  have h_le_3456 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have h_loc_11102 : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have tan_101 : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_le_3456)
  have h_mem_1226 : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast tan_101
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log h_mem_1226 h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem eventual_index_bound_of_galois_measure (hH : com_125.galois_field_measure_condition) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ),
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      com_125.profile_comparison sc.n (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter)
          fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0)
        (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter)
          fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.InvariantPairApproximation sc q (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter)
          fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := matrix_family_prime_weight_condition.exists_logarithmic_scale_exponent 0 (max cF C)
  refine ⟨max continuous_dbar_norm_sq_sum (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS i₀ hi₀ e he
  have h_ne_zero_817 : continuous_dbar_norm_sq_sum ≤ c := le_trans (le_max_left _ _) hc
  have h_loc_13642 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have h_le_3767 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_loc_7234
  have hme_102 : Θ ^ c ≤ sc.T := hS.finite_family_condition_35
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.log_bound hS.exists_normal_closure_valuations.scale_error_le_fourth_pow)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_loc_9644 := CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx h_ne_zero_817 hS.exists_normal_closure_valuations
  have h_le_8806 : Θ ^ continuous_dbar_norm_sq_sum ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 h_ne_zero_817) hme_102
  have h_loc_6797 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this h_loc_6797
    linarith
  obtain ⟨h_loc_2635, h_loc_16275, h_mem_1191⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter h_loc_9644 (Nat.zero_le _) hS.exists_small_power_specialization h_loc_7234
    h_le_8806 hS.log_radius_bound hi₀' hS.steps_eq_ceil_log_two
  obtain ⟨hst, h_loc_19803, h1b, hsupp⟩ := ExponentialWeights.finite_ball_weight_sequence_bound hS.hh hS.hη hS.complex_coordinates hS.nat_abs_le_level_bound i₀ linear_approximation_filter hS.steps_eq_ceil_log_two
  have h_le_1699 : (1 : ℝ) ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β := (one_le_pow₀ pol_110).trans h_loc_16275.2.2.1
  have h_le_8096 : (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have h_le_3732 : (1 : ℝ) ≤ h := h_le_1699.trans h_le_8096
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    exact h7.trans (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1528 : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) h_lt_228
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le h_mem_1528]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h_lt_228
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_loc_3706 (Nat.cast_nonneg sc.n)
    linarith [hS.log_bound_trans]
  have h_loc_14488 : Real.log h ≤ Θ := by
    have h_loc_16353 : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) pol_110
    exact (Real.log_le_log hS.hh h_loc_16353).trans hS.linear_relation
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have h_loc_16353 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
    exact (Real.log_le_log adj_101 h_loc_16353).trans hS.linear_relation
  have h_loc_3952 : com_125.profile_comparison sc.n (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) ≤ sc.T := by
    have h_le_5584 : (1 : ℝ) ≤ 3 * h := by linarith
    refine (com_125.profile_comparison_self_le_log hst.1 h1b h_le_5584 fun j μ eva_108 =>
      ⟨lt_of_le_of_lt h_le_1699 (hsupp j μ eva_108).1, (hsupp j μ eva_108).2⟩).trans ?_
    have h_loc_12444 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have h_le_2791 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hlo_200 : 0 ≤ Real.log (3 * h) := Real.log_nonneg h_le_5584
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul h_loc_1916 (by rw [h_loc_12444]; linarith) hlo_200 h_le_3767.le
      _ ≤ Θ ^ 3 := mul_add_two_le_cube h_loc_7234
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 (by omega)
      _ ≤ sc.T := hme_102
  have hlo_102 : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (linear_factor_le_pow h_loc_7234 cF).trans (pow_le_small_rpow h_le_5806 adj_101 (by omega) hme_102)
  have h_le_6995 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, h_arg_14139⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨matrix_radius_condition, h_arg_4920⟩ : ∃ matrix_radius_condition : ℝ, matrix_radius_condition = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [h_arg_14139]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have h_loc_10017 : (m : ℝ) ≤ Θ := hS.log_eq
  have h_le_7367 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := h_arg_14139 ▸ log_product_le adj_101 he h_loc_10017 h_loc_3903
  have h_le_7457 : Real.log matrix_radius_condition ≤ ((cF : ℝ) + 1) * Θ := by
    rw [h_arg_4920, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.log_bound_trans
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.linear_relation (Nat.cast_nonneg _)
    linarith
  have h_le_3456 : 1 ≤ max A matrix_radius_condition := hA1.trans (le_max_left _ _)
  have tan_101 : 0 < ⌈max A matrix_radius_condition⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_le_3456)
  have h_loc_20728 : NeZero ⌈max A matrix_radius_condition⌉₊ := ⟨tan_101.ne'⟩
  have h_loc_3603 : Real.log ⌈max A matrix_radius_condition⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    log_ceil_max_le hA1 h_loc_7234 h_le_7367 h_le_7457 hlo_102
  refine ⟨h_loc_3952, ⌈max A matrix_radius_condition⌉₊, h_loc_20728, ?_, h_loc_3603, ?_⟩
  · rw [← h_arg_14139]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have h_loc_8098 : (1 : ℝ) ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T := by nlinarith
    have h_le_8095 : ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ h_loc_8098 (le_max_left cF C)).trans h_mem_1191
    have h_loc_4191 : sc.Y ^ sc.n * ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T) ^ cF ≤ ⌈max A matrix_radius_condition⌉₊ := by
      refine le_trans ?_ ((le_max_right A matrix_radius_condition).trans (Nat.le_ceil _))
      rw [h_arg_4920]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h_le_8096 adj_101.le) cF) (by positivity)
    exact hF w sc (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) (com_125.LogarithmicSums_1.admissible_scale_of_le   h_loc_16275 (le_max_left cF C))
      h_le_8095 hS.exists_normal_closure_valuations.eval_fderiv_eq_sum h_loc_2635.1.2 _ _ hst h_loc_19803 h1b h_loc_4191
      (h_loc_3603.trans (le_trans (by linarith [Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)])    h_le_6995))

end ExtendedRiemannHypothesis_1.Base.MeasurableBaseSets
