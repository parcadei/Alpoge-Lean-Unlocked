import P.BoxDivisibilityOfSeparation_M82845
import P.PolynomialDifferentiationPropertyHolds_M34702
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G

theorem exists_fiber_sum_ge_div (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := weighted_degree_sequence_condition.exists_linear_le_two_pow (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_loc_21879 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := exists_pow_bound ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY h_loc_1991 def_100 => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le def_100
  set E := Real.exp Z with hle_121
  have h_loc_11651 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_loc_1991
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with blo_104
  have bracket_quadratic_form_le : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have complex_block_matrix : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_368 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 complex_block_matrix
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have definable_formula_exists_arrays : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have mutual_dependence_and_separation_1 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ number_field_polynomial_4
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_368, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul definable_formula_exists_arrays mutual_dependence_and_separation_1 (Nat.cast_nonneg _) (by positivity)
  have le_one_sub_inv_mul : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 complex_block_matrix, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, le_one_sub_inv_mul.trans ?_, le_one_sub_inv_mul.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul def_100 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_368, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ number_field_polynomial_4 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_loc_21879.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem finite_index_span_condition_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : finite_index_span_condition U N) (hN : N ≤ N') : finite_index_span_condition U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem MonodromySubspaceConditions.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : MonodromySubspaceConditions N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    MonodromySubspaceConditions N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, h_le_4510⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (le_one_sub_inv_mul i j).trans (by exact_mod_cast hN),
    fun i j => (iterate_two_pow_le_ack i j).trans (by exact_mod_cast hN), iterate_ack_le_higher_ack, a7, finite_index_span_condition_mono iterate_ack_six_le_ack_eight hN, finite_index_span_condition_mono hierarchy_le_of_domain_vector hN, finite_index_span_condition_mono h_le_4510 hN⟩
theorem chart_estimate_of_coordinate_action (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) {G : ℕ} {a : HasComplexityBound G} (h : a.projective_chart_valuation_estimate) (γ : GermExpressionBound G) : (a.map (act_on_analytic_coordinates γ)).projective_chart_valuation_estimate :=
  ⟨h.1, ((tensor_valuation_bound G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((deriv_eq_sub_base_value G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem exists_approximation_of_small_range (dot_product_singleton_words : matrix_translation_half_bound) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → is_admissible_matrix.lie_subspace_compatible 𝔩 T → is_admissible_matrix.SmallRangeSequence 𝔩 T → PolynomialExpressionBound 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_arg_6425, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, h_le_4510, h_loc_24500⟩ := he 𝔩 T N h1 h2 h4
  have hα : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)) := (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_loc_15340 : SiegelGeometry.RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q s₀)) h_arg_6425 𝔩 := iterate_ack_le_higher_ack
  have evr_100 := (((linear_independence_eq g r _ (linear_independence_eq g r _ hα).1).2.2.2 𝔩 h_arg_6425 fun A => by
    rw [h_loc_15340, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨blm_100, -, def_100, -⟩ := (analytic_compatibility g r T h1.1).2.2.1 h_arg_6425 evr_100.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast le_one_sub_inv_mul i j, fun i j => by exact_mod_cast iterate_two_pow_le_ack i j, blm_100,
    def_100 (iterate_ack_six_le_ack_eight h3) ▸ h_loc_15340, hierarchy_le_of_domain_vector, h_le_4510, h_loc_24500⟩

theorem analytic_matrix_submodule_bound (red : valuation_reduction_principle) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (polynomial_differentiation : weighted_degree_sequence_condition.symmetric_comparison_on_ball) (valuation_aeval_eq_one_map : weighted_degree_sequence_condition.analytic_differential_hypothesis_2) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1)
    (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (differential_bound_of_generators : normalizer_and_conjugation_compatibility) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (norm_leading_coeff_mul_le : matrix_differential_condition_3) (submodule_bound_of_analytic_estimates : theta_intermediate_polynomial_condition) (lie_102 : intermediate_field_valuation_extension_property) : uniform_transform_bound_2 := by
  classical
  intro g r c₀
  obtain ⟨c, hc, h_loc_10644⟩ := red g
  obtain ⟨_, -, hE⟩ := valuation_aeval_eq_one_map (g + r)
  obtain ⟨coordinate_transform, hB⟩ := exists_uniform_lattice_bound_1 g r
  obtain ⟨projection_relations_vanish, hR⟩ := norm_leading_coeff_mul_le g r c hc
  obtain ⟨leibniz_defect_le_1, hM⟩ := exists_approximation_of_small_range dot_product_singleton_words linear_independence_eq analytic_compatibility ms g r c hc
  obtain ⟨e, s1, s2⟩ := submodule_bound_of_analytic_estimates g r
  obtain ⟨assemble_modular_levels, hC⟩ := lie_102 (power_series_order_ideal (g + r)) (power_series_order_ideal (g + r))
  obtain ⟨a1, harnack_imaginary_part⟩ : ∃ a, a = 2 * (coordinate_transform + 1) * projection_relations_vanish + 2 * leibniz_defect_le_1 := ⟨_, rfl⟩
  obtain ⟨a3, analytic_germ_condition_holds⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := exists_fiber_sum_ge_div c₀ ((a3 + 2) * assemble_modular_levels)
  obtain ⟨c2, h2⟩ := exists_pow_bound (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_loc_1991 => ?_⟩
  obtain ⟨evr_100, blm_100, def_100⟩ := D.base
  have hY := D.two
  have map_zeta_ratio : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, bracket_quadratic_form_le, ht, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := hp Y Z a.R hY h_loc_1991 def_100
  have h_loc_11651 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have deformed_anticommutator : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  generalize Real.exp Z ^ (m + 1) = X at eva_104 definable_exists_finite_coefficient_data x1 deformed_anticommutator
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_loc_1991).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := double_pow_le_succ hX k
    have h3 := double_pow_le_succ hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have term_le_of_neg_translate : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨exists_symplectic_action_with_shift, n1, power_growth_estimate_of_le_pow⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (double_pow_le_succ hX a1))⟩
  have polynomial_bound_by_sixth_power := st _ _ (e + 1) (st exists_symplectic_action_with_shift _ (e + 1) power_growth_estimate_of_le_pow)
  rw [← analytic_germ_condition_holds] at polynomial_bound_by_sixth_power
  have eight_mul_sq_le_add_three_cube := (term_le_of_neg_translate exists_symplectic_action_with_shift).1
  have mixed_sum_le_cube := (term_le_of_neg_translate ((exists_symplectic_action_with_shift + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [blm_100, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, exists_bounded_eval_multiple lam (a.β (j / Q)) ∈ 𝒯 ∧
      finite_index_span_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q))))).toSubmodule (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : GermExpressionBound (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ PolynomialExpressionBound (arithmetic_lie_lift ⊥ (exists_bounded_eval_multiple lam (a.β (j / Q)))) N ∧ laurent_series_compatible γ ∧ has_normalized_inverse_data exists_symplectic_action_with_shift γ.1 ∧
        has_normalized_inverse_data exists_symplectic_action_with_shift γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, MonodromySubspaceConditions exists_symplectic_action_with_shift q v₀ s₀ 𝔥 U L (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hlo_118 := evr_100.1
    obtain ⟨m1, N, h_loc_23591, h_le_4384⟩ := D.pairing_bound_of_geometric_decay j Q q0 (hj.le.trans bracket_quadratic_form_le) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := chart_estimate_of_coordinate_action deriv_eq_sub_base_value tensor_valuation_bound evr_100 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (act_on_analytic_coordinates δ (a.β a.c)))
      (sym (act_on_analytic_coordinates δ (a.β (j / Q)))) := polynomial_differentiation _ _ ok _ hball
    have wei_121 : sym (act_on_analytic_coordinates δ (a.β a.c)) ∈ exi_130 _ := ok.2.2 (mem_ball_self hlo_118)
    have tez_100 : act_on_analytic_coordinates δ (a.β (j / Q)) ∈ weight_submonoid _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ wei_121).2.2.2 _ tez_100).2
    have spe_100 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (blm_100 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, mem_subfield_of_algebraic_sequence⟩ := hB lam _ tez_100
    have triple_sub_one_mul_eq_zero := (mem_subfield_of_algebraic_sequence (X ^ 2) (by linarith) (by linarith [D.sz]) (normalized_inverse_mono spe_100 (by linarith))).2
    rw [(hB lam _ (evr_100.2.2 hball)).2.1 δ hδ] at u1 triple_sub_one_mul_eq_zero
    obtain ⟨γ, hγ, hr⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c h_loc_10644 _ u1
    have up : (X ^ 2) ^ coordinate_transform ≤ (X ^ 2) ^ (coordinate_transform + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (coordinate_transform + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨normalized_inverse_mono triple_sub_one_mul_eq_zero.1 up, normalized_inverse_mono triple_sub_one_mul_eq_zero.2.1 up, normalized_inverse_mono triple_sub_one_mul_eq_zero.2.2 up⟩ hγ hr
    have valuation_sum_mul_le_1 : ((X ^ 2) ^ (coordinate_transform + 1)) ^ projection_relations_vanish ≤ exists_symplectic_action_with_shift := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have derivation_coordinate_eq_sum := (differential_bound_of_generators g r _ (D.mem m1)).2.2.2 δ hδ
    have h_loc_2074 := (differential_bound_of_generators g r _ u1).2.2.2 γ hγ
    have map_zeta_ratio_inv_action := ((linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 γ hγ).1).2.2.2 _ _ h_loc_2074).1 γ rfl N
      (((linear_independence_eq g r _ ((dot_product_singleton_words g r).2.2.1 δ hδ).1).2.2.2 _ _ derivation_coordinate_eq_sum).1 δ rfl N h_loc_23591)
    have ad := (differential_bound_of_generators g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((core_condition_22 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad map_zeta_ratio_inv_action
    have hG' := hG.mono (show (N + 2) ^ leibniz_defect_le_1 ≤ exists_symplectic_action_with_shift by
      have : ((N : ℝ) + 2) ^ leibniz_defect_le_1 ≤ exists_symplectic_action_with_shift := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * leibniz_defect_le_1 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have integer_ring_criterion_of_saturation : (exists_symplectic_action_with_shift : ℝ) ≤ ((exists_symplectic_action_with_shift + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 eight_mul_sq_le_add_three_cube
    exact ⟨m1, finite_index_span_condition_mono (s2 _ γ _ _ (normalized_inverse_mono g1 (valuation_sum_mul_le_1.trans integer_ring_criterion_of_saturation)) (normalized_inverse_mono g2 (valuation_sum_mul_le_1.trans integer_ring_criterion_of_saturation)) h_loc_2074
      (finite_index_span_condition_mono (s1 _ _ _ _ _ _ _ _ hG') (term_le_of_neg_translate exists_symplectic_action_with_shift).2)) (term_le_of_neg_translate _).2, N, γ,
      (h_le_4384.trans definable_formula_exists_arrays).trans (pow_le_pow_right₀ map_zeta_ratio (by omega)), h_loc_23591, hγ, normalized_inverse_mono g1 valuation_sum_mul_le_1, normalized_inverse_mono g2 valuation_sum_mul_le_1, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := (hC (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => mem_subfield_of_algebraic_sequence _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, mem_subfield_of_algebraic_sequence _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ assemble_modular_levels polynomial_bound_by_sixth_power)) (Real.exp_pos _).le).trans definable_exists_finite_coefficient_data)
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨arithmetic_lie_lift ⊥ (arithmeticAction_1 δ.1 (exists_bounded_eval_multiple lam (a.β (eventually_eq_of_equal_invariants / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Finset.mem_filter.1 hj0
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, N, γ, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, q, v₀, s₀, 𝔥, U, L, differential_generating_system_seven⟩ := key j (Finset.mem_range.1 f1)
  have curve_point_bound_of_auxiliary_bounds : (exists_symplectic_action_with_shift : ℝ) ≤ (((exists_symplectic_action_with_shift + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (eight_mul_sq_le_add_three_cube.trans mixed_sum_le_cube)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), shifted_commutator_sandwich_eq_zero,
    LieSubalgebra.toSubmodule_injective (f2.trans lie_bracket_matrix_intertwine.symm), N, _, γ, mul_106, polynomial_bound_by_sixth_power.trans deformed_anticommutator, ad_mul_vec_eq_inclusion_mul_ad_mul_projection,
    (key eventually_eq_of_equal_invariants (Finset.mem_range.1 map_ring_bifiltration_exp_mul_exp)).2.1, scaled_product_le_scaled_sq, normalized_inverse_mono connected_invariant_open_comparison curve_point_bound_of_auxiliary_bounds, normalized_inverse_mono card_orthogonal_set_le curve_point_bound_of_auxiliary_bounds, _, _, _, _, _, _, differential_generating_system_seven.mono (eight_mul_sq_le_add_three_cube.trans mixed_sum_le_cube)⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
