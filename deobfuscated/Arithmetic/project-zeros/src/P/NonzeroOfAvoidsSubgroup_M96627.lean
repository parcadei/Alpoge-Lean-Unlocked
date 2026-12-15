module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.AdjointInvariantProjector_M93831
public import P.FiniteBallEstimate_M71805

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMeasureSum_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem nonzero_of_avoids_subgroup : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50), 1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M →
    100 ≤ z → z ≤ h_arg_11094 → sc.n * Real.log sc.Y ≤ z → ExtendedRiemannHypothesis_1.AdjointInvariantProjector c' sc (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x h_arg_11094 Θ sc h η M z hh hη complex_coordinates hx st hz h_arg_13508 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) st.step.pow_le
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans st.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_le_3975 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_le_306 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_ne_zero_38 : (0 : ℤ) ≤ matrix_sequence_bound_1.integer_scale η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_le_3975.le hη.le)
  have hne_109 : ((g.K : ℕ) : ℤ) = matrix_sequence_bound_1.integer_scale η := by
    show (((matrix_sequence_bound_1.integer_scale η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_ne_zero_38, sub_zero]
  have h_loc_5254 : (g.K : ℝ) = ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, hne_109]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_loc_5254]
    exact (Int.ceil_lt_add_one _).le
  have h_loc_12435 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_loc_14572 : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_le_306 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have h_le_3112 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have h_le_5467 : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_loc_12435
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 complex_coordinates
    linarith
  have h_cont_120 : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcc)
  have h_loc_2028 : FiniteMeasureScaleBounds c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_loc_14572.trans theta_pow_le_scale_1, h_le_5467.trans (by linarith [sc.hundred_le_thirtieth_power]), ?_, ?_, ?_, st.exists_normal_closure_valuations.valuation_identity,
      fun P hP => ⟨(st.exists_normal_closure_valuations.thin P hP).1, (st.exists_normal_closure_valuations.thin P hP).2.trans ?_⟩, st.exists_normal_closure_valuations.scale_bounds_1⟩
    · rw [st.exists_normal_closure_valuations.eval_fderiv_eq_sum]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
    · rw [hβ]
      exact st.exists_normal_closure_valuations.prime_estimate_identity
    · rw [hβ]
      exact (pow_le_pow_right₀ pol_110 hcc).trans st.exists_normal_closure_valuations.scale_pow_le_2
    · rw [hβ]
      exact (pow_le_pow_right₀ h_loc_16353 hcc).trans st.exists_normal_closure_valuations.lower_scale_ge
    · rw [hβ]
      exact (pow_le_pow_right₀ h_loc_16353 hcc).trans st.exists_normal_closure_valuations.bound_trans_eq
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
      exact le_trans h1 (sc.exists_computable_growth_exponent P hP).2
    have h_loc_4200 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have h_loc_3706 : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨h_loc_2028, hz, h_arg_13508.trans st.theta_lower_bound, (pow_le_pow_right₀ h_le_5806 hcc).trans st.step.pow_le, hn, hnz, h_loc_14572, h_le_5467,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have h_loc_8439 : (0 : ℝ) < z := by linarith
    have h1 : h_arg_11094 ^ (-((3 : ℕ) : ℝ)) = (h_arg_11094 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.hundred_le]), Real.rpow_natCast]
    have h2 := st.scale_eq_4
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos h_loc_8439 3) (pow_le_pow_left₀ h_loc_8439.le h_arg_13508 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ h_loc_16353 hcc).trans st.exists_normal_closure_valuations.bound_eq_trans

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteMeasureSum_4
