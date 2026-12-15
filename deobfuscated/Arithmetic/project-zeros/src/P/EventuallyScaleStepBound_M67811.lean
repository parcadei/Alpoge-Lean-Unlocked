module
public import P.ScaleStepHypotheses_M34784
public import P.UltrascaleModularBounds_M00699
public import P.ExistsUniformPrimeThresholds_M88318
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

namespace LogGrowth

theorem finite_ball_condition_transfer {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc h_arg_1857 : ℝ} (hz : h_arg_1857 ≤ zc) (hS : finite_ball_condition w sc h η m k₀ k₁ lo U h_arg_1857) :
    finite_ball_condition w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem scale_log_bounds {ce c C₀ : ℕ} {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ}
    (s : ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have h_loc_7234 := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have h_loc_3391 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have matrix_submodule_eq : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_7234 3
    norm_num at h1
    linarith
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ pol_110).trans s.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_7148 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_le_8421 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log adj_101 hTY
  have h_loc_1099 : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.mul_log_height_le_dim, mul_le_mul_of_nonneg_left h1 hc0]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.error_le_inv_two_pow
    have h_loc_20184 := s.inv_sq_pos
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨h_loc_3391, hh, h_le_7148, h_le_8421, h_loc_1099, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩

end LogGrowth

open LogGrowth

theorem scale_step_index_bound (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ}
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_arg_11094 → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    finite_ball_condition w sc h η m k₀ (integer_threshold η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_arg_4546, hF⟩ := ultrascale_modular_bounds 1
  obtain ⟨h_arg_12463, hL⟩ := ScaledFiltrationCompatibility.exists_uniform_prime_thresholds hH
  refine ⟨max h_arg_4546 h_arg_12463, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_621⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_arg_9100, h_mem_895, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_arg_11094 Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨h_loc_22471, -, h_le_3076, h_le_5352, h_le_6472, -⟩ := hcF hx (ScaleStepHypotheses.mono hx h_arg_9100 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_le_3076.trans (h_le_5352.trans h_le_6472)
  obtain ⟨h_loc_3391, hh, h_le_7148, h_le_8421, h_loc_6340, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := scale_log_bounds s hc3 hTY
  have h_loc_7234 := s.step.ge
  have h_le_881 := s.theta_lower_bound
  have h_loc_20184 := s.inv_sq_pos
  have hlt_103 : η ≠ 0 := h_loc_20184.ne'
  have h_le_2539 := s.step.eta
  have h_le_7144 := s.step.error_le_inv_two_pow
  have h_le_2888 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_8154 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_22210 : 100 ≤ sc.T := by linarith
  have h_loc_10648 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.measure_eq_of_bound
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_loc_5814 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_895
  have h_le_6856 : 2 ≤ Real.log sc.Y := h_le_7148.trans h_le_8421
  have h_loc_5891 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_loc_5814 (by linarith)) h_loc_6340
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have h_loc_732 : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (h_le_881.trans theta_pow_le_scale_1)
  have h_le_3696 : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, h_loc_21562, h_loc_10654⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h_loc_21562)
  have h_le_6437 : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast h_loc_10654
    linarith
  have tan_101 : (0 : ℝ) < q₀ := by linarith
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_lt_780 := Real.log_two_lt_d9
  have val_151 : ((integer_threshold η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [integer_threshold]; exact Int.ceil_lt_add_one _
  have h_loc_5511 : Real.log 2 / η ≤ ((integer_threshold η : ℤ) : ℝ) := by rw [integer_threshold]; exact Int.le_ceil _
  have h_loc_9441 : ((integer_threshold η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right val_151 h_loc_20184
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_lt_380 : (0 : ℝ) < ((integer_threshold η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_loc_5194 h_loc_20184) h_loc_5511
  have h_le_1442 : k₀ ≤ integer_threshold η := by
    have : (0 : ℤ) < integer_threshold η := by exact_mod_cast h_lt_380
    omega
  have h_le_6272 : Real.exp (((integer_threshold η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((integer_threshold η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_loc_9441
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have h_loc_3384 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
  have h_loc_12721 : Real.exp ((integer_threshold η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((integer_threshold η : ℤ) : ℝ) - k₀) * η = ((integer_threshold η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have h_loc_24386 : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right h_le_6272 h_loc_24386
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left h_loc_3384 h_loc_24386
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have log_height_linear_family : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left h_loc_732 (inv_nonneg.mpr log_height_linear_family.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.exists_normal_closure_valuations.scale_mul_inv_le_tau
  have hlen : ((integer_threshold η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr h_loc_20184.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_le_2539 (by linarith)
        _ = Θ ^ 2 := by ring
    have h_le_274 : ((integer_threshold η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr h_loc_20184.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_10648 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left h_le_6856 form_nonneg_of_mem
    linarith
  have h_loc_13516 : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h_lt_382 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := h_lt_382 ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have h_loc_3603 : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log tan_101 h_le_6437
  have bounded_integral_weighted_coeff : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left h_loc_3603 (Nat.cast_nonneg m)) h_loc_5891
  have h_loc_19093 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_le_6512 : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) h_le_3696).trans h_le_8421
  have h_loc_13279 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_loc_19093
    have h2 := mul_le_mul_of_nonneg_left h_le_6512 form_nonneg_of_mem
    have h3 := mul_le_mul_of_nonneg_left h_le_6856 form_nonneg_of_mem
    linarith
  exact ⟨finite_ball_condition_transfer bounded_integral_weighted_coeff (h_mem_621 c h_mem_895 B x w sc h η m k₀ (integer_threshold η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.exists_normal_closure_valuations h_loc_22471 h_loc_20184 (by linarith) h_le_1442 hq (h_le_6437.trans h_le_3696) h_loc_12721 h_loc_732 hτ (h_le_6272.trans (by linarith)) hlen
    hm hlo h_loc_13516), h_loc_13279⟩

theorem eventually_scale_step_bound (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ}
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    finite_ball_condition w sc h η m 0 (matrix_sequence_bound_1.integer_scale η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_arg_4546, hF⟩ := ultrascale_modular_bounds 1
  obtain ⟨h_arg_12463, hL⟩ := ScaledFiltrationCompatibility.ultrascale_power_bounds_imp_estimate hH
  refine ⟨max h_arg_4546 h_arg_12463, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_621⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_arg_9100, h_mem_895, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_arg_11094 Θ w sc h η M m U hx s hm hU
  obtain ⟨h_loc_22471, -, h_le_3076, h_le_5352, h_le_6472, -⟩ := hcF hx (ScaleStepHypotheses.mono hx h_arg_9100 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_le_3076.trans (h_le_5352.trans h_le_6472)
  obtain ⟨h_loc_3391, hh, h_le_7148, h_le_8421, h_loc_6340, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := scale_log_bounds s hc3 hTY
  have h_loc_7234 := s.step.ge
  have h_loc_20184 := s.inv_sq_pos
  have hlt_103 : η ≠ 0 := h_loc_20184.ne'
  have h_le_2539 := s.step.eta
  have h_le_7144 := s.step.error_le_inv_two_pow
  have h_le_2888 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_8154 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have h_loc_10648 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.measure_eq_of_bound
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_loc_5814 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_895
  have h_le_6856 : 2 ≤ Real.log sc.Y := h_le_7148.trans h_le_8421
  have h_loc_5891 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_loc_5814 (by linarith)) h_loc_6340
  have h_le_3975 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_le_306 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have val_151 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [matrix_sequence_bound_1.integer_scale]; exact Int.ceil_lt_add_one _
  have h_loc_5511 : Real.log 1.8 / η ≤ ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) := by rw [matrix_sequence_bound_1.integer_scale]; exact Int.le_ceil _
  have h_loc_9441 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right val_151 h_loc_20184
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_380 : (0 : ℝ) < ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_le_3975 h_loc_20184) h_loc_5511
  have h_le_1442 : (0 : ℤ) ≤ matrix_sequence_bound_1.integer_scale η := by
    have : (0 : ℤ) < matrix_sequence_bound_1.integer_scale η := by exact_mod_cast h_lt_380
    omega
  have h_le_6272 : Real.exp (((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_loc_9441
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_274 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_loc_20184.le) (by linarith)
    linarith
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have h_mem_945 : Real.log 5 ≤ 3 * Real.log 2 := by
    have differential_control_of_integrality : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← differential_control_of_integrality]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_le_1000 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have bounded_integral_weighted_coeff : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_le_1000
    have h2 := mul_le_mul_of_nonneg_left h_mem_945 form_nonneg_of_mem
    have h3 := mul_le_mul_of_nonneg_left exc_100.le form_nonneg_of_mem
    linarith
  have h_loc_13279 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_11107.le form_nonneg_of_mem
    have h2 := mul_le_mul_of_nonneg_left h_le_6856 form_nonneg_of_mem
    linarith
  exact ⟨finite_ball_condition_transfer bounded_integral_weighted_coeff (h_mem_621 c h_mem_895 B x w sc h η m 0 (matrix_sequence_bound_1.integer_scale η)
    (3 * sc.n * Real.log sc.Y) U s.exists_normal_closure_valuations h_loc_22471 h_loc_20184 (by linarith) h_le_1442
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.exists_normal_closure_valuations.prime_estimate_identity)
    (h_le_6272.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right h_loc_10648 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left h_le_6856 form_nonneg_of_mem
      linarith) hU), h_loc_13279⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
