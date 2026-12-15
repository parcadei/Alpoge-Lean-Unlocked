module

public import P.ScaleStepHypotheses_M34784
public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.FiniteBallConditionMono_M29408
public import P.ResidueConditionMono_M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMass

theorem rpow_common_base {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have adj_101 : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101, ← Real.rpow_neg adj_101]; norm_num

theorem integer_scale_mul_le_one {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) : (matrix_sequence_bound_1.integer_scale η : ℝ) * η ≤ 1 := by
  unfold matrix_sequence_bound_1.integer_scale
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem integer_scale_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ matrix_sequence_bound_1.integer_scale η := by
  unfold matrix_sequence_bound_1.integer_scale
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem local_bound_of_parity_and_scale {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have adj_101 : 0 < T := by linarith
  have hlo_200 : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one hlo_200
  have ten_101 : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) adj_101]
    norm_cast
  have h_loc_17545 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [h_loc_17545, ← ten_101]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [h_loc_17545]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), ten_101, Real.rpow_one]; ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMass

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

set_option maxHeartbeats 800000 in
theorem root_family_estimate (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ}
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {D R o ε U : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ h_arg_11094 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : RationalBoxApproximation w sc h η (dyadic_root_certificates h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_certificates h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, h_loc_7240⟩ := scale_error_le_1
  obtain ⟨h_arg_8928, prime_level_bound, hW⟩ := eventually_scale_step_bound hH
  obtain ⟨h_arg_4546, hF⟩ := ultrascale_modular_bounds (max prime_level_bound (max cS 10))
  refine ⟨max h_arg_4546 h_arg_8928, max prime_level_bound (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨bounded_projection_weight, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max bounded_projection_weight cS), ?_⟩
  intro B x h_arg_11094 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst h_loc_852 hmn dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0 h_loc_17854 h_le_1001 h_le_1058 hε0 congruent_one_pow
    h_lt_176 h_loc_18332 h_loc_6109 s
  have h_loc_20755 := hst.mono hx (le_max_left cF (max bounded_projection_weight cS)) le_rfl le_rfl
  have h_loc_11009 := hst.mono hx ((le_max_left bounded_projection_weight cS).trans (le_max_right cF (max bounded_projection_weight cS)))
    (le_max_left prime_level_bound (max cS 10)) le_rfl
  obtain ⟨h_loc_22471, heC, h_loc_2794, h_arg_13534, h_le_6472, -, h_loc_22492, h_arg_10378, h_le_8218, h_arg_3121⟩ := hF' hx h_loc_20755
  clear hF hF'
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := h_loc_22471.1
  have h_loc_19907 : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) continuous_matrix_eq_2
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_19907
  clear continuous_matrix_eq_2
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_6123 : 10 ≤ max prime_level_bound (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max prime_level_bound (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have h_le_4801 : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ pol_110 h_loc_6123).trans h_arg_3121
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans h_le_4801
  have log_height_linear_family : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_3767 : 0 < Θ := by linarith
  have hlt_103 : 0 < η := hst.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 10000 := hst.step.error_le_inv_two_pow
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have harnack_imaginary_part : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have polynomial_differentiation : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have h_le_474 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have h_loc_11685 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul log_height_linear_family.ne' adj_101.ne'
  have h_loc_14488 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have h_loc_12477 : sc.T ≤ sc.Y := h_loc_2794.trans (h_arg_13534.trans h_le_6472)
  have h_loc_3706 : 1 ≤ Real.log sc.Y := h_le_474.trans (Real.log_le_log adj_101 h_loc_12477)
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.log_growth_bound_1.trans hst.theta_lower_bound
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left h_loc_3706 form_nonneg_of_mem]
  have h_le_2736 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.theta_lower_bound
  have h_loc_11141 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have h_le_4045 : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [h_loc_11685]; linarith) (by positivity)).trans h_loc_6109
  have h_le_7647 : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_le_6265 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul log_height_linear_family.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have h_le_524 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_3732 (one_le_pow₀ pol_110))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := h_lt_176.trans hst.theta_lower_bound
  have hn2 : 2 ≤ sc.n := hst.step.measure_eq_of_bound
  have h_loc_5194 := Real.log_two_gt_d9
  have coordinate_height_bound_one : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this h_loc_5194.le (by norm_num) (by positivity)]
  obtain ⟨h_loc_1606, h_loc_22993, h_loc_15072⟩ := FiniteMass.rpow_common_base pol_110
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have h_le_1820 : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) h_loc_6123).trans h_le_8218
  have h_le_2236 : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_1820
  have h_le_7845 : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_le_1820
  have h_loc_14708 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans h_le_1820)
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := le_trans (by norm_num) h_loc_14708
  have h_le_2319 : t ^ 2 ≤ sc.T := by rw [← h_loc_1606]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_loc_7220 : (100 : ℝ) ≤ t := le_trans (by norm_num) h_loc_14708
  have exc_101 : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right h_loc_7220 exc_101]
  have height_pair_one : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_loc_15676 : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_loc_14708 : (10 : ℝ) ^ 6 ≤ t) exc_101]
  have pointed_extension_bound : t ≤ t ^ 100 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_le_2080 : 100 * t ^ 100 ≤ sc.T := by
    rw [← h_loc_1606]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right h_loc_7220 (pow_nonneg exc_101 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  rw [h_loc_22993] at dedekind_valuation double_le_scaled_pow
  obtain ⟨hj1, hj2, h_loc_7593⟩ := FiniteMass.local_bound_of_parity_and_scale pol_110
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with h_loc_22285
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h_loc_5194.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have h_le_535 : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left h_le_474 h_loc_11141, mul_nonneg h_loc_11141 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_le_2386 : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have h_le_8164 : 2 * j * h₀ ≤ e := by omega
  have bounded_integral_weighted_coeff : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have h_loc_6289 : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right h_loc_6289 (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have h_le_5989 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_16604 : (5 : ℝ) ≤ Θ ^ (max prime_level_bound (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have h_le_146 : 5 * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right h_loc_16604 h_le_5989) h_arg_10378
  have h_le_7339 : o₁ sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hcle : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_571 : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hc0 : 0 ≤ prime_power_residue_family_condition.rational_ultrascale_residue_scale sc := by unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_1241 : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) h_le_3767.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt h_loc_1241
      _ = Θ := Real.sqrt_sq h_le_3767.le
  have h_le_4414 := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have h_loc_22144 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq h_le_7647 (by linarith) h_le_3767.le]
  have h_loc_21124 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
  have h_le_4541 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 adj_101.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have combine_arithmetic_bounds : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) h_le_3767.le]
    have h_loc_2407 : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul polynomial_differentiation combine_arithmetic_bounds h_loc_2407 (by linarith)]
  have h_loc_6250 : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg exc_101 100]
  obtain ⟨hSup, h_le_1280⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx h_loc_11009 hmn h_loc_6250
  have h_loc_15871 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max bounded_projection_weight cS) : ℕ) := by
      exact_mod_cast (le_max_right bounded_projection_weight cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_loc_11685]; linarith
    have h3 := hst.mul_log_height_le_dim
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have h_le_439 : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg h_le_3767.le 3), pow_nonneg h_le_3767.le 3]
  have h_loc_3391 : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg h_le_3767.le 3]
  have h_le_3115 : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_le_7845
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by linarith
  have h_le_1057 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_19907 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg adj_101.le 8)]
  have h_le_4862 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left h_le_4801 (by positivity)
  have h_le_1936 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have h_loc_2305 : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have h_le_6906 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have h_loc_2888 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left h_le_6906 (pow_nonneg adj_101.le 6)]
  have h_loc_10696 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_loc_19907 adj_101.le]
  have h_le_4339 : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg adj_101.le 8]
  have local_valuation_transfer_of_variable_family : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← h_loc_1606]
    field_simp
  have h_le_7608 : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) exc_101]
  have h_le_6445 : 6 * Θ ≤ U := by linarith
  have exists_bounded_automorphy_factor_1 := h_loc_7240 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := matrix_sequence_bound_1.integer_scale η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (hle_112 := sc.T⁻¹) e j h₀
    h_loc_22471 (heC.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hCS))) hSup h_loc_852 log_height_linear_family hlt_103
    (FiniteMass.integer_scale_nonneg hlt_103) bounded_integral_weighted_coeff le_rfl coordinate_height_bound_one
    (by rw [h_loc_22993]; linarith [mul_le_mul hM hz (by linarith) h_le_3767.le])
    h_loc_22492
    (by linarith [mul_le_mul hM hz (by linarith) h_le_3767.le])
    (by
      have combine_arithmetic_bounds : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ h_le_3767.le]
      have h_loc_2407 : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul polynomial_differentiation (mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right pol_110 (pow_nonneg adj_101.le 7), pow_nonneg adj_101.le 7])
    (by linarith [mul_le_mul polynomial_differentiation h_loc_5105 hlo_118 (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have h_ne_zero_861 : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left h_le_3115 log_height_linear_family.le
      have submodule_independence := mul_le_mul_of_nonneg_left h_loc_10696 log_height_linear_family.le
      have finite_module_eq : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (pow_nonneg adj_101.le 7)]
      linarith [mul_le_mul polynomial_differentiation hA h_ne_zero_861 (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [h_loc_22993]; linarith [pow_nonneg exc_101 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    h_le_1280 Fintype.card_pos
    (by rw [h_loc_22993]; linarith)
    (by linarith)
    hj1 hj2 h_le_8164
  obtain ⟨s0, hs0⟩ := exists_bounded_automorphy_factor_1 s
  have combined_bound_eq : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
  have h_le_7338 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right combined_bound_eq (pow_nonneg adj_101.le 7)]
  obtain ⟨s1, hy⟩ := RationalBoxApproximation.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left h_le_7338 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg h_le_3767.le 3)])
    (by
      rw [h_loc_15072, local_valuation_transfer_of_variable_family]
      have h_mem_2084 : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right h_mem_2084 h_le_1001
      have h2 := mul_le_mul_of_nonneg_right h_mem_2084 h_le_4541
      have h3 := mul_le_mul_of_nonneg_right h_le_7608 h_le_4541
      linarith)
    (by
      have polynomial_condition_6 := FiniteMass.integer_scale_mul_le_one hlt_103 (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have h_lt_663 : (m : ℝ) * (((matrix_sequence_bound_1.integer_scale η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left polynomial_condition_6 hm0]
      have h_loc_24654 : Real.sqrt (m * (((matrix_sequence_bound_1.integer_scale η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h_lt_663 (by positivity))
      have hlo_101 : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right harnack_imaginary_part h_le_571,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact residue_condition_mono
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 h_le_5989,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
