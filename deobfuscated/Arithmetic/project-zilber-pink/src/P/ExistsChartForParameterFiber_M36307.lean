import Mathlib
import P.ValuationComparisonOfLinearForms_M61171

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace mutual_dependence_and_separation_1

theorem large_degree_power_bounds (h0 : complex_block_matrix) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖complex_transform z‖ ∧ ‖complex_transform z‖ ≤ 2 ∧ ‖component_mul_projection_apply z‖ ≤ 7 ∧ ‖prod_ratio_le_of_pointwise_le z‖ ≤ 10 ^ 24 ∧ ‖lift_compatibility_of_intertwining z‖ ≤ 10 ^ 36 ∧
      ‖commute_or_bounded_common_multiple z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := h0.2 z h1
  have projection_eq_of_bracket_eq_zero := Real.pi_gt_three
  have transpose_mul_form_eq_form_mul := Real.pi_lt_d4
  have q : ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ ≤ 1 / 20 := by
    rw [norm_q_param_1, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have finite_prime_condition_of_max_valuation_diff : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ 1 := by
    rw [norm_q_param_1, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ := by
    rw [norm_q_param_1, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have finite_prime_condition_of_max_valuation_diff : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at finite_prime_condition_of_max_valuation_diff
    exact finite_prime_condition_of_max_valuation_diff.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have eval_sum_smul_basis : ‖complex_transform z‖ = ‖complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have evr_100 := norm_le_one_add_of_sub le_one_sub_inv_mul
  have blm_100 := one_sub_le_norm_1 le_one_sub_inv_mul
  have s1 : 1 / 10 ^ 11 ≤ ‖complex_transform z‖ := by
    rw [eval_sum_smul_basis]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖complex_transform z‖ ≤ 2 := by
    rw [eval_sum_smul_basis]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have mul_vec_eq_zero_of_det_ne_zero : ‖(complex_transform z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖component_mul_projection_apply z‖ ≤ 7 := by linarith [norm_le_one_add_of_sub a1]
  have Q : ‖complex_auxiliary_function_1 z‖ ≤ 100 := by linarith [norm_le_one_add_of_sub a2]
  have R : ‖projection_relations_vanish z‖ ≤ 1000 := by linarith [norm_le_one_add_of_sub a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show prod_ratio_le_of_pointwise_le z = complex_auxiliary_function_1 z * (complex_transform z)⁻¹ * (complex_transform z)⁻¹ by rw [prod_ratio_le_of_pointwise_le]; ring]
    exact (norm_mul_entry_le (norm_mul_entry_le Q mul_vec_eq_zero_of_det_ne_zero) mul_vec_eq_zero_of_det_ne_zero).trans (by norm_num)
  · rw [show lift_compatibility_of_intertwining z = projection_relations_vanish z * (complex_transform z)⁻¹ * (complex_transform z)⁻¹ * (complex_transform z)⁻¹ by rw [lift_compatibility_of_intertwining]; ring]
    exact (norm_mul_entry_le (norm_mul_entry_le (norm_mul_entry_le R mul_vec_eq_zero_of_det_ne_zero) mul_vec_eq_zero_of_det_ne_zero) mul_vec_eq_zero_of_det_ne_zero).trans (by norm_num)
  · rw [show commute_or_bounded_common_multiple z = component_mul_projection_apply z * (complex_transform z)⁻¹ by rw [commute_or_bounded_common_multiple]; ring]
    exact (norm_mul_entry_le P mul_vec_eq_zero_of_det_ne_zero).trans (by norm_num)

theorem norm_sub_le_of_small_ball {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem exists_chart_for_parameter_fiber {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have exists_subst_hom_preserving_constant : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := norm_sub_le_of_small_ball hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (exists_subst_hom_preserving_constant hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v wed_100 => ((hx v (exists_subst_hom_preserving_constant wed_100)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v wed_100 => norm_sub_le_of_small_ball hd hM wed_100) hw hz
    have mul_106 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at mul_106
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem local_sq_error_cutoff_estimate (h0 : complex_block_matrix) (hd : smooth_map_condition_1) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ EllipticFunctionArithmetic.matrix_point_compatibility, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, differential_order_condition_1 (differential_family_on U) 1 x)
    (exists_linear_derivation_matrix : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn prod_ratio_le_of_pointwise_le U ∧ ∀ z ∈ U, lift_compatibility_of_intertwining z ≠ 0) ∨ (InjOn lift_compatibility_of_intertwining U ∧ ∀ z ∈ U, prod_ratio_le_of_pointwise_le z ≠ 0)) :
    ∃ D, projections_preserve_neg_eigenspace D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have exists_subst_hom_preserving_constant : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ EllipticFunctionArithmetic.matrix_point_compatibility := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => exists_chart_for_parameter_fiber (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ EllipticFunctionArithmetic.matrix_point_compatibility, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have eventually_one_le_weighted_norm_sq : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (exists_subst_hom_preserving_constant hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn eventually_one_le_weighted_norm_sq
    have b := Complex.continuous_im.comp_continuousOn eventually_one_le_weighted_norm_sq
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := exists_finite_valuation_neighborhood isOpen_ball (chh.mono ball_subset_closedBall)
  have h_mem_1109 : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : FermionicVacuumRelations (differential_family_on U) 5 := by
    refine vacuum_relations_of_nonvanishing h0 hd hU (fun z hz => hc z (exists_subst_hom_preserving_constant (h_mem_1109 z hz))) (exists_linear_derivation_matrix U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (h_mem_1109 z hz)).2.2 w (h_mem_1109 w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (h_mem_1109 z hz)).1)
  have pu : differential_order_condition_1 (differential_family_on U) 1 u := phi_algebra_map_mul (differential_order_sub (hp U) (differential_order_const 1 _)) (differential_order_const 0 _)
  obtain ⟨pr, pi⟩ := differential_order_iff_re_im.1 pu
  have c := exists_finite_valuation_cover_2 (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, lie_derivation_defects⟩ := differential_family_estimate h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (fg_adjoin_and_is_transcendence_basis (algebraic_relation_of_cofinite_specializations 2 1) ((pr.mul pr).add (pi.mul pi))) (algebraic_relation_of_cofinite_specializations 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => commute_or_bounded_common_multiple z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      differential_order_const 2 _, differential_order_const 2 _, differential_order_const 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), algebraic_relation_of_cofinite_specializations 2 0]
    have analytic_action_of_algebraic_data := exists_subst_hom_preserving_constant (h_mem_1109 z hz)
    obtain ⟨-, s2, P, G2, -, arithmetic_compatibility_of_three_comparisons⟩ := large_degree_power_bounds h0 (im z analytic_action_of_algebraic_data).1 (im z analytic_action_of_algebraic_data).2
    obtain ⟨-, -, -, -, derivative_transformed_section, -, -, bounded_complexity_of_uniform_implication, -⟩ := h0.1 z (hc z analytic_action_of_algebraic_data)
    have r1 : ‖commute_or_bounded_common_multiple z - commute_or_bounded_common_multiple z₀‖ ≤ 1 / 2 := (norm_sub_le_of_small_ball
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (large_degree_power_bounds h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (h_mem_1109 z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have map_zeta_ratio_inv_action : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 analytic_action_of_algebraic_data).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (norm_mul_entry_le (norm_mul_entry_le map_zeta_ratio_inv_action s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have com_109 := ((hasDerivAt_id' z).sub_const z₀).fun_mul derivative_transformed_section
    have shifted_commutator_sandwich_eq_zero := (com_109.mul_const 1).deriv
    have mul_106 := (com_109.fun_mul (bounded_complexity_of_uniform_implication.sub_const (commute_or_bounded_common_multiple z₀))).deriv
    have triple_mul_le_cube : ‖complex_transform z * commute_or_bounded_common_multiple z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := norm_mul_entry_le s2 arithmetic_compatibility_of_three_comparisons
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have h_loc_20936 : ‖-(commute_or_bounded_common_multiple z ^ 2 + prod_ratio_le_of_pointwise_le z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_add_le_of_ultrametric (norm_mul_entry_le arithmetic_compatibility_of_three_comparisons arithmetic_compatibility_of_three_comparisons) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have exi_122 := norm_add_le_of_ultrametric (norm_mul_entry_le o s2) (norm_mul_entry_le map_zeta_ratio_inv_action (norm_mul_entry_le (norm_mul_entry_le norm_normalization_constant_le_seven s2) triple_mul_le_cube))
    have evr_100 := norm_mul_entry_le exi_122 o
    have blm_100 := norm_add_le_of_ultrametric (norm_mul_entry_le exi_122 r1) (norm_mul_entry_le (norm_mul_entry_le map_zeta_ratio_inv_action s2) (norm_mul_entry_le (norm_mul_entry_le norm_normalization_constant_le_seven s2) h_loc_20936))
    rw [← shifted_commutator_sandwich_eq_zero] at evr_100
    rw [← mul_106] at blm_100
    have def_100 : |(complex_normalization_constant * component_mul_projection_apply z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (norm_mul_entry_le ?_ le_rfl)
      have := norm_mul_entry_le norm_normalization_constant_le_seven P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have par_102 : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (h_mem_1109 z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have auxiliary_height_bound := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← homogeneous_relation_of_graded_vanishing (du z (hc z analytic_action_of_algebraic_data)), ← fderiv_im_apply (du z (hc z analytic_action_of_algebraic_data))] at auxiliary_height_bound
    have polynomial_matrix_data_1 := mul_le_mul_of_nonneg_right (add_le_add evr_100 blm_100) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [lie_derivation_defects]
  have analytic_action_of_algebraic_data : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨analytic_action_of_algebraic_data, ?_⟩
  have := (ch z (ball_subset_closedBall analytic_action_of_algebraic_data)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end mutual_dependence_and_separation_1

open mutual_dependence_and_separation_1 in
theorem mutual_dependence_of_block_conditions : complex_block_matrix → coordinate_field → smooth_map_condition_1 → mutual_dependence_and_separation_1 := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := large_degree_power_bounds h0 (z := z₀) (by linarith) (by linarith)
  have residue_approximation_of_discrete_norm : 6 * (1 / 10 ^ 11) ≤ ‖complex_normalization_constant‖ * ‖complex_transform z₀‖ := mul_le_mul six_le_normalization_norm s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖lift_compatibility_of_intertwining z₀‖
  · refine local_sq_error_cutoff_estimate h0 hd h1 h2 (x := prod_ratio_le_of_pointwise_le) (x' := fun z => complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ ana_101 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, derivative_transformed_section, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (derivative_transformed_section.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, assemble_complex_blocks, -⟩ := large_degree_power_bounds h0 a b
      have : ‖-lift_compatibility_of_intertwining z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_entry_le (norm_mul_entry_le norm_normalization_constant_le_seven s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have mul_106 : 1 ≤ ‖prod_ratio_le_of_pointwise_le z₀‖ := by
      by_contra mul_106
      push Not at k mul_106
      have differential_system_splitting := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (prod_ratio_le_of_pointwise_le z₀ ^ 3) (lift_compatibility_of_intertwining z₀ ^ 2)
      rw [differential_system_splitting, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) mul_106.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine local_sq_error_cutoff_estimate h0 hd h1 h2 (x := lift_compatibility_of_intertwining) (x' := fun z => complex_normalization_constant * complex_transform z * (-prod_ratio_le_of_pointwise_le z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ projection_eq_of_bracket_eq_zero fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, derivative_transformed_section, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (derivative_transformed_section.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := large_degree_power_bounds h0 a b
      have : ‖-prod_ratio_le_of_pointwise_le z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := norm_mul_entry_le G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_mul_entry_le (norm_mul_entry_le norm_normalization_constant_le_seven s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) mul_106
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end ContinuousDifferentiability_1.K
