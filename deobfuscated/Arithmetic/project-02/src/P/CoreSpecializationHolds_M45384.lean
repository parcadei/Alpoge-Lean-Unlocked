import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace finite_type_prime_condition_1

theorem pow_le_sqrt_pow_of_double_exponent {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end finite_type_prime_condition_1

open finite_type_prime_condition_1 in
theorem core_specialization_holds : core_specialization := by
  intro auxiliary_condition_25 number_field_bound_16 nnreal_estimate number_field_prime_criterion_3 prime_measure_spec nnreal_log_spec A n ι _ _ K dep τ
    hN hS R q m hG
  unfold prime_distribution_condition_3
  intro y e h_loc_4049 he h_arg_5237
  have hML : SmallHeightProjectorCriteria K := nnreal_estimate K hN
  obtain ⟨h_lt_879, -, -⟩ := number_field_prime_criterion_3 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_lt_879
  have h_loc_8905 : K.S.residue_approximation_outside_small_exception R.I₀ R.I (g • y) (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    auxiliary_condition_25 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 h_arg_5237
      (prime_measure_spec K dep τ hN hS R q m g hoff)
  obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, hlo_173⟩ := hN.depth
  have h_loc_21462 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast exists_normalized_moment_derivative
  have h_le_8625 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast has_deriv_at_linear_mul_difference
  have h_loc_8346 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hlo_173
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := pow_le_sqrt_pow_of_double_exponent hN.re_quadratic_form_pos.le h_loc_21462
  have hs0 : 0 < √2 ^ K.j₀ := (hN.prime_pow_pos 21).trans_le hs
  have h_loc_24619 := hML.mv g y h_loc_4049.1
  have h_loc_10409 : K.AdjointInvariantProjector (g • y) := h_loc_24619.2.2.2.2 h_loc_4049
  have hY : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have hδ : 0 ≤ 2 * (isi_100 y.exists_maximal_ideal_of_valuation + e) := by positivity
  have h_le_8075 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ThetaAdditionLaw := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hundred_le_Q; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (has_deriv_at_linear_mul_difference.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num))
      _ ≤ K.S.ThetaAdditionLaw := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_power_representation
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.base_constant_pos.le (one_le_mul_of_one_le_of_one_le (hN.one_le_relation_prime_pow 10) hρ)
  have exists_homogeneous_specialization : K.S.scaled_observable_preserves_invariant_tensors ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.scaled_observable_preserves_invariant_tensors.trans (div_le_self hN.scale_j_pos.le (hN.one_le_relation_prime_pow 60))).trans hN.low.2.2.1).trans hX
  have h_le_406 : 0 ≤ K.S.scaled_observable_preserves_invariant_tensors := by
    have := K.S.exists_bihomogeneous_coordinates.nonneg
    unfold SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors
    positivity
  have h_loc_21879 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.scaled_observable_preserves_invariant_tensors) ≤ K.S.auxiliary_matrix_minor := by
    have h_loc_24386 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.base_constant_pos.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.prime_pow_pos 42]) (hN.mul_pow_le_of_mul_le (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.scaled_observable_preserves_invariant_tensors)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul h_le_8625 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 h_loc_24386
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.auxiliary_matrix_minor := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.prime_density_constant < K.S.card := by
    apply hN.lt_card_of_cons_linear_independent
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.mul_pow_le_of_mul_le (i := 2) (j := 10) (by norm_num)
      have a2 := hN.mul_pow_le_of_mul_le (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_relation_prime_pow 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.prime_density_constant ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.prime_density_constant_le hN.prime_density_constant.1 (by positivity)
    have spe_100 := mul_le_mul_of_nonneg_right e1 hN.first_scale_nonneg
    linarith [hN.one_le_mu]
  have ha0 : 0 ≤ K.eval_append_rename_right 11 * K.J := mul_nonneg (hN.scale_function_pos 11).le hN.scale_j_pos.le
  have harnack_imaginary_part : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.prime_pow_pos 10).le hN.eventually_lambda_pos.le) hN.scale_j_pos.le
  have ha' : 0 ≤ K.eval_append_rename_right 60 * K.J := mul_nonneg (hN.scale_function_pos 60).le hN.scale_j_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.scale_j_pos.le (hN.prime_pow_pos 60).le
  have main := number_field_bound_16 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (nnreal_log_spec K dep τ hN hS R q m hG) ha0 harnack_imaginary_part ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) e _
    h_loc_10409 h_le_8075 h_loc_21879 h_loc_8905 hδ he hcard
  simp only [h_loc_24619.2.1] at main
  have hvol : (A.exi_101 q).compact_chart_density_gluing (R.field_range_le_of_ratios_generate q m) = 0 :=
    ((A.exi_101 q).filtration_projection_properties ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_loc_17885 : (A.exi_101 q).compact_chart_density_gluing (g • R.field_range_le_of_ratios_generate q m) = 0 := (A.density_smul q g _).1.trans hvol
  have pol_110 : A.prime_local_weight_1 q (g • R.field_range_le_of_ratios_generate q m) (g • y) = A.prime_local_weight_1 q (R.field_range_le_of_ratios_generate q m) y :=
    (K.S.exists_bihomogeneous_coordinates.twist.inv q g (R.field_range_le_of_ratios_generate q m)).2 y h_loc_4049.1
  have polynomial_relation_iff := (K.S.exists_bihomogeneous_coordinates.twist.exists_eval_growth_lipschitz q (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) h_loc_17885 hvol).2.1 (g • y)
  rw [h_loc_24619.2.1, pol_110] at polynomial_relation_iff
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_loc_22077 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.bounded_complexity_polynomial_locus.1])
  have h_loc_16413 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.eval_append_rename_right 11 * K.J := by
    have h1 := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation (K := K) 0
    have h2 := hN.scale_pow_mul_shift (a := 2) (i := 11) (j := 13) rfl
    rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.eval_append_rename_right 13) * K.J := by rw [h1]; ring
      _ = 2 * K.eval_append_rename_right 11 * K.J := by rw [h2]
  have homogeneous_component_mem_move : Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)) ≤
      2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation :=
    calc Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m))
        ≤ Real.log (q : ℕ) * (isi_100 y.exists_maximal_ideal_of_valuation * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) exh_100
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * isi_100 y.exists_maximal_ideal_of_valuation := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * isi_100 y.exists_maximal_ideal_of_valuation :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_22077
            (mul_nonneg (by positivity) hN.eventually_lambda_pos.le)) hY
      _ = 2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by rw [h_loc_16413]
  have s1 : -A.prime_local_weight_1 q (R.field_range_le_of_ratios_generate q m) y ≤
      -A.prime_local_weight_1 q (R.field_range_le_of_ratios_generate q m) (g • y) + 2 * K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    have := (abs_le.1 polynomial_relation_iff).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with h_arg_4937
  have hJY : 0 ≤ K.J * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg hN.scale_j_pos.le hY
  have c0 : P / s ≤ K.eval_append_rename_right 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left harnack_imaginary_part (hN.prime_pow_pos 21) hs
      _ = K.eval_append_rename_right 11 * K.J := by
          rw [hP, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.eval_append_rename_right 60 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    have g1 : (K.j₀ : ℝ) * K.eval_append_rename_right 60 ≤ K.eval_append_rename_right 11 :=
      calc (K.j₀ : ℝ) * K.eval_append_rename_right 60 ≤ (K.Q : ℝ) ^ 2 * K.eval_append_rename_right 60 :=
            mul_le_mul_of_nonneg_right h_loc_8346 (hN.scale_function_pos 60).le
        _ = K.eval_append_rename_right 58 := hN.scale_pow_mul_shift rfl
        _ ≤ K.eval_append_rename_right 11 := hN.weighted_valuation_bound (by norm_num)
    calc (K.j₀ : ℝ) * (K.eval_append_rename_right 60 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation = ((K.j₀ : ℝ) * K.eval_append_rename_right 60) * (K.J * isi_100 y.exists_maximal_ideal_of_valuation) := by
          ring
      _ ≤ K.eval_append_rename_right 11 * (K.J * isi_100 y.exists_maximal_ideal_of_valuation) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.eval_append_rename_right 11 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by ring
  have c2 : P * (2 * (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) / s + 2 * (e + K.S.trdeg_of_independent_coordinate_polynomials)) =
      4 * (P / s) * isi_100 y.exists_maximal_ideal_of_valuation + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.trdeg_of_independent_coordinate_polynomials) := by ring
  have curve_point_vanishing_of_fiber_hypotheses : 4 * (P / s) * isi_100 y.exists_maximal_ideal_of_valuation ≤ 4 * (K.eval_append_rename_right 11 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h_le_8672 : K.eval_append_rename_right 11 * K.J ≤ P := by
    rw [hP, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.eventually_lambda_pos.le hN.scale_j_pos.le) (hN.one_le_relation_prime_pow 11)).trans
      (by nlinarith [hN.one_le_relation_prime_pow 10, mul_pos hN.eventually_lambda_pos hN.scale_j_pos])
  have integer_ring_criterion_of_saturation : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have evr_100 := hN.mul_pow_le_of_mul_le (i := 10) (j := 11) (by norm_num)
    have blm_100 : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right evr_100 (mul_nonneg hN.eventually_lambda_pos.le hN.scale_j_pos.le)
      linarith
    linarith
  have curve_point_bound_of_auxiliary_bounds : P * K.S.trdeg_of_independent_coordinate_polynomials ≤ K.eval_append_rename_right 50 * K.J :=
    calc P * K.S.trdeg_of_independent_coordinate_polynomials ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 harnack_imaginary_part
      _ = K.eval_append_rename_right 50 * K.J := by
          rw [hP, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
          field_simp
  have valuation_extension_of_approximation : 8 * (K.eval_append_rename_right 11 * K.J) * isi_100 y.exists_maximal_ideal_of_valuation ≤ K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 10) (j := 11) (by norm_num)) hN.scale_j_pos.le
    linarith [ha0]
  have polynomial_reduction_of_finite_count : 2 * (K.eval_append_rename_right 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.eval_append_rename_right 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.eval_append_rename_right 60 * K.J := by
      rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.scale_j_pos.le hN.eventually_one_le_scale_1)
        (hN.prime_pow_pos 60).le
    have f2 : K.eval_append_rename_right 50 * K.J ≤ K.eval_append_rename_right 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.scale_j_pos.le
    have map_ring_bifiltration_exp_mul_exp : K.eval_append_rename_right 60 * K.J ≤ K.eval_append_rename_right 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (by norm_num)) hN.scale_j_pos.le
    have lie_bracket_matrix_intertwine : 100 * (K.eval_append_rename_right 41 * K.J) ≤ K.eval_append_rename_right 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (by norm_num)) hN.scale_j_pos.le
    have bracket_eq_zero_of_fixed : 0 ≤ K.eval_append_rename_right 41 * K.J := mul_nonneg (hN.scale_function_pos 41).le hN.scale_j_pos.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
