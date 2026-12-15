module
public import P.ScaleStepHypotheses_M34784
public import P.RationalMatrixAlgebraConditions_M91135
public import P.SeparatedScaleBounds_M23067
public import P.SevenLeScale_M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

namespace NonnegativeLog_3

theorem le_rpow_inv_of_pow_le_1 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end NonnegativeLog_3

theorem ultrascale_modular_bounds : ∀ c' : ℕ, ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → ScaleStepHypotheses ce c c' B x h_arg_11094 Θ sc h η M →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions c' h_arg_11094 sc h η M ∧ FiniteIndexData.SeparatedScaleBounds (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x h_arg_11094 Θ sc h η M _hx s
  have h_le_3253 : c' ≤ 1000000 * (c' + 1) := by omega
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_mem_2028 : (100 : ℝ) ≤ h_arg_11094 := s.hundred_le
  have h_loc_2794 : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_2794
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_3913 : sc.T ≤ h * sc.T := by nlinarith
  have ten_101 : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ h_le_5806 hm).trans s.step.pow_le
  have scaled_root_bound : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk det_ne_zero_1 =>
    NonnegativeLog_3.le_rpow_inv_of_pow_le_1 h_le_3767.le hk (ten_101 k det_ne_zero_1)
  have h_le_2271 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact scaled_root_bound 1000 (by norm_num) (by omega)
  have hlt_103 : 0 < η := s.inv_sq_pos
  have h_le_2539 : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ h_le_3767 hlt_103]
    exact s.step.eta
  have h_loc_434 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := ten_101 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.exists_normal_closure_valuations.eval_fderiv_eq_sum]
    exact inv_anti₀ (pow_pos adj_101 k) (pow_le_pow_right₀ pol_110 hk)
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    refine ⟨h_loc_434, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ h_arg_11094 := s.log_growth_bound_1
        _ ≤ Θ := s.theta_lower_bound
        _ ≤ _ := h_le_2271
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have h_le_5352 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ h_loc_7722 (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.exists_normal_closure_valuations.lower_scale_ge
  have h_le_5299 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_loc_7722 h_le_3253
  have h_loc_21124 : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos adj_101 c') (pow_le_pow_right₀ pol_110 h_le_3253)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_le_4956 : ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions c' h_arg_11094 sc h η M :=
    { exists_small_power_specialization := h_loc_22471
      linear_count_le_log_cube := he c' (by omega)
      prime_estimate_identity := s.exists_normal_closure_valuations.prime_estimate_identity
      lower_scale_ge := h_le_5299.trans s.exists_normal_closure_valuations.lower_scale_ge
      bound_trans_eq := h_le_5299.trans s.exists_normal_closure_valuations.bound_trans_eq
      valuation_identity := s.exists_normal_closure_valuations.valuation_identity
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.exists_normal_closure_valuations.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [h_loc_21124]) (Nat.cast_nonneg _)
      scale_bounds_1 := s.exists_normal_closure_valuations.scale_bounds_1
      bound_eq_trans := h_le_5299.trans s.exists_normal_closure_valuations.bound_eq_trans
      power_le_tensor_height := (pow_le_pow_left₀ (by linarith) s.theta_lower_bound c').trans (ten_101 c' h_le_3253)
      cubic_splitting_bound := (pow_le_pow_right₀ pol_110 h_le_3253).trans h_loc_2794
      step_bound := s.step.names.trans h_le_2271
      inv_sq_pos := hlt_103
      scale_eq_4 := s.scale_eq_4
      scaled_log_sq_le := (Real.log_le_log adj_101 h_le_3913).trans s.hT
      log_scale_bound_1 := (le_mul_of_one_le_left (by linarith [sc.one_le_log_scale_1]) hn1).trans s.log_growth_bound_1
      log_scale_1 := s.log_growth_bound_1
      log_bound_6 := by
        rw [Real.rpow_neg adj_101.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact scaled_root_bound 2 (by norm_num) (by omega)
        exact (inv_anti₀ h_le_3767 h2).trans h_le_2539
      power_bound := (pow_le_pow_right₀ (pol_110.trans sc.cubic_splitting_bound) h_le_3253).trans s.exists_normal_closure_valuations.growth_pow_le_lambda }
  have polynomial_relation_iff : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := polynomial_relation_iff.trans (le_mul_of_one_le_left (by positivity) h_le_3732)
  have matrix_submodule_eq : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_2794
  have h_loc_2635 : FiniteIndexData.SeparatedScaleBounds (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { bound_refl := h_loc_22210.trans hS1
      power_lower_bound := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_loc_434
      scale_condition_eq := hS1
      log_identity := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right matrix_submodule_eq (by positivity)
      inv_scale_le := (one_div sc.T).le
      inv_le_one_1 := inv_le_one_of_one_le₀ pol_110
      exists_bounded_degree_coefficients := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos adj_101 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_3732 (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_loc_7722 (by omega)
          _ ≤ sc.ω.Λ := s.exists_normal_closure_valuations.bound_trans_eq⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    NonnegativeLog_3.le_rpow_inv_of_pow_le_1 (pow_nonneg h_le_3767.le _) (by norm_num)
      (by rw [← pow_mul]; exact ten_101 _ (by omega))
  have h_le_6141 : Θ ^ c' * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η := by
    calc Θ ^ c' * prime_power_residue_family_condition.neg_mul_error_bound sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [prime_power_residue_family_condition.neg_mul_error_bound, Real.rpow_neg adj_101.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_le_3767 _) hA) (pow_nonneg h_le_3767.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos h_le_3767 c').ne', one_mul]
      _ ≤ η := h_le_2539
  have h_le_1837 : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact NonnegativeLog_3.le_rpow_inv_of_pow_le_1 (pow_nonneg h_le_3767.le _) (by norm_num)
      (by rw [← pow_mul]; exact ten_101 _ (by omega))
  exact ⟨h_loc_22471, he c' (by omega), h_le_3913, h_le_5352, sc.lower_scale_le_height, h_le_4956, h_loc_2635, h_le_6141, h_le_1837,
    (pow_le_pow_right₀ pol_110 h_le_3253).trans h_loc_2794⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
