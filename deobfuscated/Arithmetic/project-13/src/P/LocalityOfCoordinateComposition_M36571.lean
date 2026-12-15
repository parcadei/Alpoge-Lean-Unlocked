import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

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
  have h_loc_8905 : K.S.mem_valuation_relation_of_basis_power R.I (g • y) (2 * (isi_100 y.exists_maximal_ideal_of_valuation + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (auxiliary_condition_25 K.S R.F).sym R.I g y e (10 * K.π) _ 1 h_arg_5237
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
  have main := number_field_bound_16 K.S R.I _ _ _ _ _ _ (nnreal_log_spec K dep τ hN hS R q m hG) ha0 harnack_imaginary_part ha' hμ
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section
variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n}

private theorem scale_separation_bound (h : K.ScaleSeparationBounds_1) {ℓ N X₀ h_arg_14502 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_loc_11491 : ℓ ≤ K.L) (h_le_5730 : 0 ≤ X₀) (h_arg_4140 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_le_5304 : 0 ≤ h_arg_14502) (h_arg_12152 : h_arg_14502 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.eval_append_rename_right 50 * X₀ + K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)) + 1) ≤
      N * ((K.eval_append_rename_right 9 - 2 * K.eval_append_rename_right 10) * K.lam * K.J) := by
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.eventually_lambda_pos
  have hQ := h.re_quadratic_form_pos
  have hL := h.length_pos_1
  have lie_103 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg lie_103 (mul_nonneg homogeneous_pred.le blo_104.le)
  have h_loc_10333 : (K.Q : ℝ) ^ 8 * K.eval_append_rename_right 50 = K.eval_append_rename_right 42 :=
    h.scale_pow_mul_shift (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_loc_19638 : (K.Q : ℝ) ^ 31 * K.eval_append_rename_right 73 = K.eval_append_rename_right 42 :=
    h.scale_pow_mul_shift (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.eval_append_rename_right 60 = K.eval_append_rename_right 73 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 60
  have b₁ : ℓ * (N * K.eval_append_rename_right 50 * X₀) ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_loc_11491 h_le_5730).trans h_arg_4140
    calc ℓ * (N * K.eval_append_rename_right 50 * X₀) = (N * K.eval_append_rename_right 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.eval_append_rename_right 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg lie_103 (h.scale_function_pos 50).le)
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_loc_10333]; ring
  have b₂ : ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50))) ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by
    have h_le_4474 : K.eval_append_rename_right 50 ≤ K.lam := (h.weighted_valuation_bound (Nat.zero_le 50)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
    have combine_arithmetic_bounds : h_arg_14502 + 2 * (N * K.eval_append_rename_right 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_le_4474 lie_103
      linarith
    have h_le_3344 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.mul_pow_le_of_mul_le (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_scale_q]
    have h_le_2297 := (h.scale_function_pos 60).le
    have h_le_1325 := (h.scale_function_pos 73).le
    calc ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)))
        ≤ K.L * (K.eval_append_rename_right 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_loc_11491 (mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_le_2297)
            (mul_nonneg h_le_2297 (add_nonneg h_le_5304
              (mul_nonneg zero_le_two (mul_nonneg lie_103 (h.scale_function_pos 50).le)))) hL.le
      _ = (K.eval_append_rename_right 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.eval_append_rename_right 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.eval_append_rename_right 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.eval_append_rename_right 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_3344 h_le_1325) hP
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by rw [← h_loc_19638]; ring
  have b₃ : ℓ ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by
    have h_loc_1625 : K.L ≤ K.J := div_le_self blo_104.le (h.one_le_relation_prime_pow 13)
    have h1 : 1 ≤ K.eval_append_rename_right 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_eval_append_rename_right_of_le_sixty (by norm_num)) hN) h.eventually_one_le_scale_1
    calc ℓ ≤ K.J := h_loc_11491.trans h_loc_1625
      _ ≤ (K.eval_append_rename_right 42 * N * K.lam) * K.J := le_mul_of_one_le_left blo_104.le h1
      _ = K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.eval_append_rename_right 10 + 3 * K.eval_append_rename_right 42 ≤ K.eval_append_rename_right 9 := by
    have c₁ := h.hundred_mul_later_le_earlier (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_later_le_earlier (i := 41) (j := 42) (by norm_num)
    have c₃ := h.weighted_valuation_bound (i := 9) (j := 41) (by norm_num)
    linarith [h.scale_function_pos 9, h.scale_function_pos 10, h.scale_function_pos 42]
  have h_loc_19757 := mul_le_mul_of_nonneg_right hm hP
  have h_le_2870 : 0 ≤ K.eval_append_rename_right 42 * (N * (K.lam * K.J)) := mul_nonneg (h.scale_function_pos 42).le hP
  have hsplit : ℓ * (N * K.eval_append_rename_right 50 * X₀ + K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50)) + 1) =
      ℓ * (N * K.eval_append_rename_right 50 * X₀) + ℓ * (K.eval_append_rename_right 60 * (h_arg_14502 + 2 * (N * K.eval_append_rename_right 50))) + ℓ := by ring
  have hgoal : N * ((K.eval_append_rename_right 9 - 2 * K.eval_append_rename_right 10) * K.lam * K.J) =
      K.eval_append_rename_right 9 * (N * (K.lam * K.J)) - 2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) := by ring
  have h_le_5222 : 2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) + 3 * (K.eval_append_rename_right 42 * (N * (K.lam * K.J))) ≤
      K.eval_append_rename_right 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.eval_append_rename_right 10 + 3 * K.eval_append_rename_right 42) * (N * (K.lam * K.J)) =
        2 * (K.eval_append_rename_right 10 * (N * (K.lam * K.J))) + 3 * (K.eval_append_rename_right 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem log_scale_estimate_2 : core_uniformity := by
  intro finite_family_eq finset_card_eq fin_spec natural_number_bound_2 finite_type_eq real_identity A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have cusp_norm_bounds := finite_family_eq K dep τ h hs
  have invariant_eq_prod_one_sub_sq := finset_card_eq K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have exh_100 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_ne_zero_134 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) exh_100
  have h_loc_11491 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.bounded_complexity_polynomial_locus.1])
  obtain ⟨a, h_arg_12763, h_arg_9391, h_arg_708, h_arg_12971⟩ :=
    fin_spec K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_loc_10441 : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)) a y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) :=
    natural_number_bound_2 K h (exists_valuation_adapted_coordinates K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.finite_index_condition_3.1 cusp_norm_bounds.zero_one_two_injective cusp_norm_bounds.kind.2
      h_arg_12763 h_arg_9391 hy
  have pro_100 : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K h).2 R.Z (hom_100 K dep) R.finite_index_condition_3 cusp_norm_bounds.card.1).1 (fun α => (cusp_norm_bounds.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.mul_pow_le_geometric_moment (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_q_pow 10
    omega
  have dst := (real_identity K h R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)) a (exists_polynomial_circuit_coefficients K dep τ) y R.y₀ (N * K.eval_append_rename_right 50) (K.eval_append_rename_right 60)
    10 100 (K.Q ^ 10) 1 pro_100 h_loc_10441 R.representation_data le_rfl (by norm_num) hc).2.1
  have modular_matrix_entry := ((A.exi_101 q).pairing_le_and_dist_sq_le y ((m : ℝ≥0) • R.y₀)).1
  rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at modular_matrix_entry
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation R.y₀.exists_maximal_ideal_of_valuation) ≤
      Real.log ((q : ℕ) : ℝ) * (A.exi_101 q).b y (R.field_range_le_of_ratios_generate q m) :=
    mul_le_mul_of_nonneg_left modular_matrix_entry exh_100
  have h_le_5730 : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 := by unfold g_of_lefschetz_and_symmetric_operators; exact Real.sqrt_nonneg _
  have h_le_5304 : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S a 0 := by unfold g_of_lefschetz_and_symmetric_operators; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (map_111 K.S (fun x => (a x : ℝ))
      (fun x => (exists_polynomial_circuit_coefficients K dep τ x : ℝ)) - (N * K.eval_append_rename_right 50 * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 +
        K.eval_append_rename_right 60 * (g_of_lefschetz_and_symmetric_operators K.S a 0 + 2 * (N * K.eval_append_rename_right 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation R.y₀.exists_maximal_ideal_of_valuation :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_ne_zero_134
  have hlo_101 := scale_separation_bound h (N := N) (Nat.one_le_cast.2 hN) h_ne_zero_134 h_loc_11491 h_le_5730 invariant_eq_prod_one_sub_sq.all h_le_5304 h_arg_708
  linarith [h_arg_12971, hI, hb, hlo_101]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem locality_of_coordinate_composition {σ : Type} [Finite σ] (Z : σ → augmented_index_sum) (int_109 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp f

private theorem linear_apply_permute_configuration {σ τ : Type} (g : configuration_permutation_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum) :
    permute_configuration g (cont_diff_at_complex_linear_apply φ Z) = cont_diff_at_complex_linear_apply φ (permute_configuration g Z) :=
  rfl

theorem number_field_norm_estimate : core_non_degeneracy := by
  intro h_loc_20273 h_arg_3926 h_loc_11661 h_arg_1266 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_15387,
    h_arg_12723, -, -, -, -, -⟩ := w_arith.E.residue_measure_theorem
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨growth_coordinate_locus, h_arg_9809, h_loc_13903⟩, h_loc_7245, -⟩ := h_arg_1266 K dep τ hN hS R q m hG
  have h_loc_8440 := h_loc_20273 K dep τ hN hS
  have special_linear := h_arg_3926 K dep τ hN hS
  have int_109 : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have hπ := hN.analytic_component_size.1
  have h_loc_3615 : FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_loc_7044 : ∀ (β : FilteredNilpotentGenerators dep) (I : K.C), |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℤ) : ℝ)| *
      Real.exp (hom_100 K dep (.inr (β, true)) + 2 * K.x * K.r + K.prime_parameter_2) ≤
        Real.exp (hom_100 K dep (.inr (β, false))) := by
    intro β I
    simp only [hom_100]
    calc |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℤ) : ℝ)| * Real.exp (K.prime_parameter_2 + 2 * K.x * K.r + K.prime_parameter_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.prime_parameter_2 + 2 * K.x * K.r + K.prime_parameter_2) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.prime_parameter_2 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.relation_scale := Real.exp_le_exp.2 (by linarith [hN.bounded_complexity_polynomial_locus.1, hN.bounded_complexity_polynomial_locus.2.2.2.1])
  obtain ⟨inv_mem_and_exists_lift, h_lt_1137⟩ := ((h_loc_11661 K hN).2 R.Z (hom_100 K dep) R.finite_index_condition_3 h_loc_8440.card.1).2.2
    (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true))
    (fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h_loc_3615 h_loc_7044
  have hW : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift R.Z) (cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z) (K.π / 4) := h_lt_1137
  have h_loc_648 : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : prime_place_data K dep × K.C) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_arg_6218 _ _ _ hW fun (x : prime_place_data K dep × K.C) v => v (.inl x.1, x.2)
  have h_loc_20764 : (fun (x : prime_place_data K dep × K.C) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact special_linear.map_inl_1 y _ x.1 x.2
  rw [h_loc_20764] at h_loc_648
  have h_loc_999 : dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ≤ m * (3 * K.eval_append_rename_right 60) :=
    h_loc_7245 inv_mem_and_exists_lift (le_trans h_loc_648 (by linarith))
  refine ⟨growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus, ?_, ?_⟩
  ·
    have hdist : dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ≤
        2 * dist (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
      calc dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)
          = dist (inv_mem_and_exists_lift • growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul growth_coordinate_locus, smul_inv_smul]
        _ ≤ dist (inv_mem_and_exists_lift • growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) +
            dist (R.field_range_le_of_ratios_generate q m) (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
            rw [_root_.dist_smul, dist_comm (R.field_range_le_of_ratios_generate q m)]; ring
    have exh_100 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_le_3717 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.bounded_complexity_polynomial_locus.1])
    have blo_104 := hN.scale_j_pos
    have h_loc_8636 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.eval_append_rename_right 11 * K.J := by
      have h1 : K.L * K.eval_append_rename_right 0 = K.eval_append_rename_right 13 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 0
      have h2 : (K.Q : ℝ) ^ 2 * K.eval_append_rename_right 13 = K.eval_append_rename_right 11 := hN.scale_pow_mul_shift rfl
      rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.eval_append_rename_right 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_loc_19638 : K.L * K.eval_append_rename_right 60 = K.eval_append_rename_right 73 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 60
    have h_le_1325 : K.eval_append_rename_right 73 ≤ K.eval_append_rename_right 11 := hN.weighted_valuation_bound (by norm_num)
    have h_loc_5274 : 100 * K.eval_append_rename_right 11 ≤ K.eval_append_rename_right 10 := hN.hundred_mul_later_le_earlier (by norm_num)
    have h_loc_21820 := hN.scale_function_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.re_quadratic_form_pos.le 2) hN.eventually_lambda_pos.le))
        (mul_nonneg (by norm_num) (hN.scale_function_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.eval_append_rename_right 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) exh_100
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := mul_le_mul_of_nonneg_right h_le_3717 hB
      _ = (4 * K.eval_append_rename_right 11 + 3 * K.eval_append_rename_right 73) * K.J := by
          linear_combination 4 * h_loc_8636 + 3 * h_loc_19638
      _ ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) blo_104.le
  ·
    have decode_assignment : uniform_polynomial_criterion (permute_configuration growth_coordinate_locus R.F) (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
        theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2))
        (K.π / 4) :=
      h_arg_6218 _ _ _ h_arg_9809 fun (x : NormalizedWeightCoordinates dep × K.C) v => v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have h_loc_586 : ∀ x, Loc (permute_configuration growth_coordinate_locus R.F x) := fun x => (int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus
    have h_loc_24832 : ∀ x : NormalizedWeightCoordinates dep × K.C, Loc (fun ω : characteristic_locus =>
        theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) :=
      fun x => locality_of_coordinate_composition R.Z int_109 fun v =>
        theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have E2 := h_arg_14450 _ _ _ inv_mem_and_exists_lift h_loc_586 h_loc_24832 decode_assignment
    have finitary_prime_condition : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)))
        (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (relation_weight_transform K dep y fun α => R.Z α ω)
            (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) (K.π / 4) :=
      h_arg_6218 _ _ _ hW fun (x : NormalizedWeightCoordinates dep × K.C) v =>
        theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have integral_polynomial_hypothesis : (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (relation_weight_transform K dep y fun α => R.Z α ω)
            (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) =
        cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l))
          (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
            theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (special_linear.lift_comp_coordinates (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [integral_polynomial_hypothesis] at finitary_prime_condition
    have E6 := h_arg_6218 _ _ _ (h_loc_15387 _ _ _ decode_assignment) fun (x : NormalizedWeightCoordinates dep × K.C) v =>
      weight_coordinate_operator K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v x
    have T : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F))
        (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) (permute_configuration growth_coordinate_locus R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_arg_12723 _ _ _ _ _ (h_arg_12723 _ _ _ _ _ E2 finitary_prime_condition) E6
    have h_loc_6666 : ∀ x, Loc (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F) x) := fun x => ((int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus).prime_power_lift_condition_reindex inv_mem_and_exists_lift
    have h_loc_20345 : ∀ x, Loc (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l))
        (permute_configuration growth_coordinate_locus R.F) x) := fun x =>
      locality_of_coordinate_composition (permute_configuration growth_coordinate_locus R.F) h_loc_586 fun v =>
        weight_coordinate_operator K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v x
    have E7 := h_arg_14450 _ _ _ growth_coordinate_locus⁻¹ h_loc_6666 h_loc_20345 T
    have hInv : permute_configuration growth_coordinate_locus⁻¹ (permute_configuration growth_coordinate_locus R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : permute_configuration (growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) R.F = permute_configuration growth_coordinate_locus⁻¹ (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F)) := by
      rw [hComp, hComp]
    rw [linear_apply_permute_configuration, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
