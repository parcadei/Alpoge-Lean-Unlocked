import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem self_lt_two_pow_1 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := self_lt_two_pow_1 x
    rw [pow_succ]
    linarith

theorem pow_le_dyadic_log_bound (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem dyadic_log_bound_le_pow {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem twice_scaled_log_le_linear {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (self_lt_two_pow_1 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem core_specialization_holds : core_specialization := by
  intro logarithmic_bound_data nnreal_estimate number_field_prime_criterion_3 prime_measure_spec nnreal_log_spec A d n ι _ _ K dep τ hN hS R q m hG
  unfold prime_distribution_condition_3
  intro y e h_loc_4049 he h_arg_5237
  have hML : SmallHeightProjectorCriteria K := nnreal_estimate K hN
  obtain ⟨h_lt_879, -, -⟩ := number_field_prime_criterion_3 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_lt_879
  obtain ⟨-, -, -, -, h_arg_4316, -, -, h_arg_9386, -⟩ := logarithmic_bound_data.eventually_transfer_to_alg_closed_fields
  have h_loc_8905 : IntegralZeroSetBounds.mem_valuation_relation_of_basis_power K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := h_arg_9386 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 h_arg_5237
      (prime_measure_spec K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have val_151 := pow_le_dyadic_log_bound K.Q
  have valuation_condition_of_analytic_hypotheses := dyadic_log_bound_le_pow (le_trans (by norm_num) hN.hundred_le_Q)
  have prime_measure_eq_4 := twice_scaled_log_le_linear (le_trans (by norm_num) hN.hundred_le_Q)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at val_151 valuation_condition_of_analytic_hypotheses prime_measure_eq_4
  have h_loc_5511 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast val_151
  have h_loc_10060 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast valuation_condition_of_analytic_hypotheses
  have h_loc_11924 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast prime_measure_eq_4
  have h_loc_24654 : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_loc_24619 := hML.mv g y h_loc_4049.1
  have h_loc_10409 : K.AdjointInvariantProjector (g • y) := h_loc_24619.2.2.2.2 h_loc_4049
  have hY : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have h_le_8075 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.ThetaAdditionLaw :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans valuation_condition_of_analytic_hypotheses)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.ThetaAdditionLaw := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_power_representation
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.base_constant_pos.le (one_le_mul_of_one_le_of_one_le (hN.one_le_relation_prime_pow 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.scaled_observable_preserves_invariant_tensors.trans (div_le_self hN.scale_j_pos.le (hN.one_le_relation_prime_pow 60))).trans hN.low.2.2.1).trans hX
  have h_loc_21879 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2) ≤ K.S.auxiliary_matrix_minor :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right h_loc_10060 (by linarith [hN.base_constant_pos])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.auxiliary_matrix_minor := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.prime_density_constant < K.S.W.card := by
    apply hN.lt_card_of_cons_linear_independent
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.mul_pow_le_of_mul_le (i := 1) (j := 10) (by norm_num)
      have a2 := hN.mul_pow_le_of_mul_le (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_relation_prime_pow 10
      rw [pow_one] at a1
      linarith [hN.re_quadratic_form_pos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.prime_density_constant ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.prime_density_constant.2.1 hN.prime_density_constant.1 (by positivity)
    have spe_100 := mul_le_mul_of_nonneg_right e1 hN.first_scale_nonneg
    linarith [hN.one_le_mu]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.prime_pow_pos 8).le hN.eventually_lambda_pos.le) hN.scale_j_pos.le
  have ha' : 0 ≤ K.eval_append_rename_right 60 * K.J := mul_nonneg (hN.scale_function_pos 60).le hN.scale_j_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.scale_j_pos.le (hN.prime_pow_pos 60).le
  have main : -prime_local_weight_1 d q (R.field_range_le_of_ratios_generate q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.eval_append_rename_right 60 * K.J)) * isi_100 (g • y).exists_maximal_ideal_of_valuation +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) * (e + K.S.trdeg_of_independent_coordinate_polynomials) +
        K.J / (K.Q : ℝ) ^ 60 :=
    h_arg_4316 K.S R.I _ _ _ _ (nnreal_log_spec K dep τ hN hS R q m hG) ha ha' hμ hN.prime_density_constant.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ h_loc_10409.1 h_loc_10409.2.1 h_loc_10409.2.2 h_le_8075 h_loc_21879 h_loc_8905 he hcard
  rw [h_loc_24654, h_loc_24619.2.1] at main
  have hvol : (A.pl q).compact_chart_density_gluing (R.field_range_le_of_ratios_generate q m) = 0 := ((A.pl q).filtration_projection_properties ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_loc_17885 : (A.pl q).compact_chart_density_gluing (g • R.field_range_le_of_ratios_generate q m) = 0 := (A.density_smul q g _).1.trans hvol
  have pol_110 : prime_local_weight_1 d q (g • R.field_range_le_of_ratios_generate q m) (g • y) = prime_local_weight_1 d q (R.field_range_le_of_ratios_generate q m) y :=
    (logarithmic_bound_data.exact.t1 A d q g (R.field_range_le_of_ratios_generate q m)).2.2.1 y h_loc_4049.1
  have polynomial_relation_iff := (logarithmic_bound_data.exact.t2 A d q (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) h_loc_17885 hvol).2.1 (g • y)
  rw [h_loc_24619.2.1] at polynomial_relation_iff
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_loc_22077 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.bounded_complexity_polynomial_locus.1])
  have h_loc_16413 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.eval_append_rename_right 11 * K.J := by
    have h1 := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation (K := K) 0
    have h2 := hN.scale_pow_mul_shift (a := 2) (i := 11) (j := 13) rfl
    rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.eval_append_rename_right 13) * K.J := by rw [h1]; ring
      _ = 2 * K.eval_append_rename_right 11 * K.J := by rw [h2]
  have homogeneous_component_mem_move : Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)) ≤ 2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation :=
    calc Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m))
        ≤ Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) exh_100
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * isi_100 y.exists_maximal_ideal_of_valuation := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * isi_100 y.exists_maximal_ideal_of_valuation :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_22077
            (mul_nonneg (by positivity) hN.eventually_lambda_pos.le)) hY
      _ = 2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by rw [h_loc_16413]
  have s1 : -prime_local_weight_1 d q (R.field_range_le_of_ratios_generate q m) y ≤ -prime_local_weight_1 d q (R.field_range_le_of_ratios_generate q m) (g • y) + 2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    have := (abs_le.1 polynomial_relation_iff).1
    rw [pol_110] at this
    linarith
  have h_ne_zero_368 : (K.Q : ℝ) ≠ 0 := hN.re_quadratic_form_pos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.eval_append_rename_right 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.prime_pow_pos 19) h_loc_5511
      _ = K.eval_append_rename_right 11 * K.J := by
          rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.eval_append_rename_right 60 * K.J) + 2 * K.eval_append_rename_right 11 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation ≤
      K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.hundred_mul_later_le_earlier (i := 11) (j := 60) (by norm_num)
    have a2 := hN.hundred_mul_later_le_earlier (i := 10) (j := 11) (by norm_num)
    have a3 : K.eval_append_rename_right 60 * K.J ≤ K.eval_append_rename_right 11 * K.J := mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.scale_j_pos.le
    have le_one_sub_inv_mul : 100 * (K.eval_append_rename_right 11 * K.J) ≤ K.eval_append_rename_right 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.scale_j_pos.le
    have iterate_two_pow_le_ack := hN.scale_function_pos 11
    nlinarith [hN.scale_j_pos]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.eventually_lambda_pos hN.scale_j_pos
    have evr_100 : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.eval_append_rename_right 60 ≤ K.lam := (hN.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
      have f2 : K.eval_append_rename_right 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.scale_j_pos.le
      have map_ring_bifiltration_exp_mul_exp : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.one_le_relation_prime_pow 8)
      linarith
    have blm_100 : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have def_100 : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.mul_pow_le_of_mul_le (i := 9) (j := 10) (by norm_num)
      have g2 := hN.mul_pow_le_of_mul_le (i := 10) (j := 11) (by norm_num)
      have lift_compatibility_of_intertwining := hN.prime_pow_pos 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul blm_100 evr_100 (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right def_100 hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have curve_point_vanishing_of_fiber_hypotheses : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) * K.S.trdeg_of_independent_coordinate_polynomials ≤ K.eval_append_rename_right 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) * K.S.trdeg_of_independent_coordinate_polynomials
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.eval_append_rename_right 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.eval_append_rename_right 49 * K.J := by
          rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
          field_simp
  have integer_ring_criterion_of_saturation : K.eval_append_rename_right 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.eval_append_rename_right 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.eval_append_rename_right 60 * K.J := by
      rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.scale_j_pos.le hN.eventually_one_le_scale_1) (hN.prime_pow_pos 60).le
    have f2 : K.eval_append_rename_right 49 * K.J ≤ K.eval_append_rename_right 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.scale_j_pos.le
    have map_ring_bifiltration_exp_mul_exp : K.eval_append_rename_right 60 * K.J ≤ K.eval_append_rename_right 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.scale_j_pos.le
    have lie_bracket_matrix_intertwine : 100 * (K.eval_append_rename_right 41 * K.J) ≤ K.eval_append_rename_right 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (by norm_num)) hN.scale_j_pos.le
    have bracket_eq_zero_of_fixed : 0 ≤ K.eval_append_rename_right 41 * K.J := mul_nonneg (hN.scale_function_pos 41).le hN.scale_j_pos.le
    linarith
  linarith [main, s1, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]

end w_arith.E.RationalUltrascale
