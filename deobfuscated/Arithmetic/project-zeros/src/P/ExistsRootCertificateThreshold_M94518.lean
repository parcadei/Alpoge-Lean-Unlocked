module

public import P.ValuationComparisonOfLinearForms_M42529
public import P.NegMulErrorBound_M48366
public import P.ExistsUniformPrimeThresholds_M88318

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

set_option maxHeartbeats 800000 in
theorem exists_root_certificate_threshold (hH : galois_field_measure_condition) : ∀ c₀ : ℕ, ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → RootEnumerationCertificate)
      (E : τ → ℕ) (U : ℝ),
    UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.InvariantPairApproximation sc (2 ^ E α) ((P α).concatenate_intervals h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.InvariantPairApproximation sc Q ((P α).concatenate_intervals h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : ResidueCellEstimate w sc (2 ^ (5 * sc.n)) ((P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ' := by
  intro c₀
  obtain ⟨h_arg_5780, hR⟩ := root_enumeration_bound c₀
  obtain ⟨h_arg_12463, hL⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ultrascale_power_bounds_imp_estimate hH
  refine ⟨max h_arg_5780 h_arg_12463, fun ce hce => ?_⟩
  obtain ⟨nat_matrix_to_real, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_621⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max nat_matrix_to_real cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have h_loc_5053 : nat_matrix_to_real ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_mem_895 : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_loc_20184 : 0 < η := hN.step.coeff_gap_sub_one
  have h_le_7144 : η ≤ 1 / 10000 := hN.step.error_le_inv_two_pow
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.exists_normal_closure_valuations.scale_pow_le_2
  have log_height_linear_family : 0 < h := by linarith
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc :=
    (hcR c h_loc_5053 Θ B x w sc h η n m τ M N e P E U log_height_linear_family h_loc_20184 (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hN.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans hN.step.pow_le
  have h_le_1350 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans h_loc_18456
  have theta_pow_le_scale_1 : 100 * Θ ≤ sc.T := by nlinarith
  have h_loc_13636 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact h_loc_18456) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have h_le_2237 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_le_6472 : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.exists_computable_growth_exponent p0 hp0).1.trans (sc.exists_computable_growth_exponent p0 hp0).2
  have h_loc_7722 : sc.T ≤ h * sc.T := by nlinarith
  have h_le_5299 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := h_loc_7722.trans (h_le_5299.trans (hN.exists_normal_closure_valuations.lower_scale_ge.trans h_le_6472))
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_le_5646 : 0 < h * sc.T := by linarith
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have h_le_4248 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_le_3940 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 h_loc_7722
  have h_le_1965 := hN.step.hT
  have h_loc_10063 : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have finite_prime_condition_of_max_valuation_diff : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← finite_prime_condition_of_max_valuation_diff]
    exact Real.log_le_log (by norm_num) (by linarith)
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_loc_24771 := hN.step.log_growth_bound_1
  have h_loc_1154 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_loc_10063 form_nonneg_of_mem
  have h_loc_9335 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have h_loc_16386 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.log_growth_le
  have h_le_6229 : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at h_le_6229
  have h_loc_10285 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_le_6229 (h_le_4248.trans h_le_3940)
  have h_loc_5814 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_895
  have h_loc_5426 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right h_loc_5814 h_le_4248).trans (mul_le_mul_of_nonneg_left h_le_3940 (by positivity))
  have h_loc_23803 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left h_le_3940 (by positivity)
  have exh_100 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have h_loc_664 : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.growth_le_two_pow α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_le_4664 : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.error_le_of_box_approximation α
    nlinarith [hN.mul_log_two_le]
  have hU := hN.hundred_le_u_of_scale_separation
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_le_7144 h3.le]
  have h_le_3975 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_le_306 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have val_151 : ((integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [integer_scale]; exact Int.ceil_lt_add_one _
  have h_loc_5511 : Real.log 1.8 / η ≤ ((integer_scale η : ℤ) : ℝ) := by rw [integer_scale]; exact Int.le_ceil _
  have h_loc_9441 : ((integer_scale η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right val_151 h_loc_20184
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_380 : (0 : ℝ) < ((integer_scale η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_le_3975 h_loc_20184) h_loc_5511
  have h_le_1442 : (0 : ℤ) ≤ integer_scale η := by
    have : (0 : ℤ) < integer_scale η := by exact_mod_cast h_lt_380
    omega
  have h_le_6272 : Real.exp (((integer_scale η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((integer_scale η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_loc_9441
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_274 : ((integer_scale η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_loc_20184.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.nat_abs_le_level_bound
  have hsup := h_mem_621 c h_mem_895 B x w sc h η m 0 (integer_scale η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.exists_normal_closure_valuations h_loc_22471 h_loc_20184 (by linarith) h_le_1442
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.exists_normal_closure_valuations.prime_estimate_identity)
    (h_le_6272.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := h_loc_664 α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.measure_eq_of_bound
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_mem_945 : Real.log 5 ≤ 3 * Real.log 2 := by
    have differential_control_of_integrality : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← differential_control_of_integrality]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_le_1000 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.nat_abs_le_level_bound
  have h_loc_16282 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' h_mem_945 h_le_1000 form_nonneg_of_mem
  have h_le_8128 : 0 ≤ Real.log (h * sc.T) := h_le_4248.trans h_le_3940
  have h_le_8149 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) h_le_8128
  have h_le_1046 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg form_nonneg_of_mem (by linarith)
  have h_loc_19370 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have h_loc_11164 : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left h_mem_945 form_nonneg_of_mem
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos h_le_5646 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_le_8726 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos adj_101 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have coordinate_height_bound_one : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [exh_100, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_loc_16282, h_loc_5426, h_loc_16386, h_loc_9335]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [exh_100, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_loc_19370, theta_pow_le_scale_1, h_loc_7234]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ h_loc_3705 h_le_3344 => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.affine_relations α)).1 (2 ^ E α) ?_ ?_
    · rw [exh_100]; exact hlo α
    · rw [exh_100]; linarith [h_le_4664 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [exh_100]
    push_cast
    linarith [h_le_4664 α, hN.mul_log_two_le]
  · have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_loc_22453 : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_loc_3705)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log h_lt_421 (by rw [pow_add]; exact_mod_cast h_le_3344)
    rw [exh_100] at h_loc_22453 hhi
    push_cast at h_loc_22453 hhi
    refine (hsup (P α) (hN.affine_relations α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [h_le_4664 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h_le_8726 (by positivity)
  · rw [exh_100]; push_cast; linarith [h_loc_664 α]
  · rw [exh_100]; push_cast; linarith [h_le_4664 α]
  · rw [exh_100]; push_cast; linarith [h_le_4664 α]
  · rw [exh_100]; linarith [h_le_4664 α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_loc_11164, h_loc_23803, h_loc_10285, h_loc_16386, h_loc_9335, h_le_8149, h_le_8128]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_loc_664 α, h_loc_1154, h_loc_10285, h_le_8149, h_le_8128, h_le_1046]
  · exact (hsup (P α) (hN.affine_relations α)).2 (2 ^ (5 * sc.n)) coordinate_height_bound_one hz2

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
