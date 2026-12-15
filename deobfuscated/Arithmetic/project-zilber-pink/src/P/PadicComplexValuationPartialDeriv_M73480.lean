import P.ScaledMatrixProductExpansion_M75841
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M58945
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.V
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness SubspaceDivisorData analytic_lipschitz_on_inner_domain complex_matrix_condition_8)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2 differential_height_family_condition)
def matrix_differential_condition_4 : Prop := bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), polynomial_differentiation_condition_1.PositiveTraceInvolution D t z → y ∈ ThetaLevelHypotheses D t → D.DifferentiablePointGerm f → (∀ x ∈ ThetaLevelHypotheses D t, isi_100 D k f x ≤ 1) →
  c * deriv_div_sub_of_eigenvectors D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ ThetaLevelHypotheses D t, SubspaceDivisorData D r x z → isi_100 D k f x ≤ ε) →
    isi_100 D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem matrix_differential_condition_4.padic_complex_valuation_partial_deriv : matrix_differential_condition_4  → aeval_congruence_differentiability_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_differential_condition_4.coe : Coe (matrix_differential_condition_4 ) (aeval_congruence_differentiability_condition ) := ⟨matrix_differential_condition_4.padic_complex_valuation_partial_deriv⟩
theorem matrix_differential_of_spanning (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : bounded_presentation_pair_estimates) (uniform_points_aux : matrix_measure_condition_3) (exi_200 : analytic_chart_condition_5) : matrix_differential_condition_4 := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, uniform_points_aux n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m exists_uniform_adjoint_residual_bound hy hf b hc tendsto_inv_pow_at_top_zero r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z exists_uniform_adjoint_residual_bound
  have map_zeta_ratio_inv_action := exists_uniform_adjoint_residual_bound.2.2.2
  have d0 : 0 ≤ deriv_div_sub_of_eigenvectors D z y := quadratic_form_nonneg_of_mem map_zeta_ratio_inv_action _
  have d1 : c₁ * deriv_div_sub_of_eigenvectors D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.exists_theta_mem_mul_with_smul_identity.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.exists_theta_mem_mul_with_smul_identity.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have mul_vec_eq_zero_of_det_ne_zero : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, deriv_div_sub_of_eigenvectors D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have integral_of_derivation_valuation_bounds : ∀ g, D.DifferentiablePointGerm g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := ((exists_bounded_integer_kernel_generators D z map_zeta_ratio_inv_action).1 g).1 h
    exact (h_loc_3617.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (h_mem_2215 _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, isi_100 D k f (χ ((4 * s) • a)) ≤ ‖commuting_span_involution_bound D k f z (χ ((4 * s) • a))‖ ∧
      ‖commuting_span_involution_bound D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * isi_100 D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have deformed_anticommutator := mul_vec_eq_zero_of_det_ne_zero 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have cubic_parameter_bound : 0 ≤ deriv_div_sub_of_eigenvectors D z x := quadratic_form_nonneg_of_mem map_zeta_ratio_inv_action _
    obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := h0 D hn x x1 z map_zeta_ratio_inv_action
    have eight_mul_sq_le_add_three_cube : lie_representation_of_adjoint_generation D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans power_growth_estimate_of_le_pow)
    have mixed_sum_le_cube : 1 ≤ 2 ^ (16 * c₁ + c₀) * lie_representation_of_adjoint_generation D x z := polynomial_bound_by_sixth_power.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have triple_mul_le_cube := one_le_pow₀ (n := k) mixed_sum_le_cube
    have continuity_condition_9 : lie_representation_of_adjoint_generation D x z ^ k ≤ √(lie_representation_of_adjoint_generation D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at triple_mul_le_cube
    rw [kernel_power_estimate D k f x z ((exists_bounded_integer_kernel_generators D z map_zeta_ratio_inv_action).2.2.1 x x1).2.1 (norm_pos_iff.2 ((exists_bounded_integer_kernel_generators D z map_zeta_ratio_inv_action).2.2.1 z map_zeta_ratio_inv_action).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 eight_mul_sq_le_add_three_cube), le_mul_of_one_le_right (norm_nonneg _) (triple_mul_le_cube.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (exi_200 m (fun s => commuting_span_involution_bound D k f z (χ ((4 * s) • a))) r _ _
    (((integral_of_derivation_valuation_bounds f hf).mul ((integral_of_derivation_valuation_bounds _ (differentiable_germ_automorphy_factor D (analytic_on_complex_ball.exists_bounded_integer_kernel_generators D z))).pow k)).div_const _) tendsto_inv_pow_at_top_zero r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, mul_vec_eq_zero_of_det_ne_zero r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem differential_matrix_of_independence (cn : smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (nm : bounded_presentation_pair_estimates) (uniform_points_aux : matrix_measure_condition_3) (exi_200 : analytic_chart_condition_5) (analytic_condition_of_finset : differential_independence_1) (lie_102 : polynomial_system_hypothesis_1) (dec : polynomial_elimination_condition_64) (exists_eval_growth_lipschitz : complex_matrix_condition_8) (exists_integral_regular_representation : multivariate_polynomial_coefficient_condition)
    (bound_of_presentation_embedding : theta_level_point_comparison) (pushout_pushout : matrix_submodule_condition_8) : matrix_submodule_condition := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨coordinate_transform, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨continuous_dbar_norm_sq_sum, hD⟩, ⟨tot_100, hC⟩, ⟨coordinate_field_const, hP⟩, ⟨extension_set_of_finset, hL⟩, ⟨h_mem_1919, -, hO⟩, h_loc_11205, -, hU⟩ :=
    pushout_pushout D₀ y₀ t₀ C₀ n, bound_of_presentation_embedding D₀ y₀ t₀ C₀ n, dec n, lie_102 n, finset_bound_of_real_estimate exists_integral_regular_representation n, exists_eval_growth_lipschitz n, matrix_differential_of_spanning exists_bounded_integer_kernel_generators nm uniform_points_aux exi_200 n, nm n
  obtain ⟨c₁, p1⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + (W ^ cN * 2 ^ h_loc_11205 + W ^ coordinate_transform)) ^ coordinate_field_const + W := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a, p2⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (extension_set_of_finset * W + 1) * ((W + 1 + (W ^ coordinate_transform + W ^ cN + h_mem_1919 + 1)) ^ tot_100 + 3) ^ coordinate_field_const + (W + (W + 1 + W ^ coordinate_transform) ^ continuous_dbar_norm_sq_sum) := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨c₂, projection_eq_of_bracket_eq_zero⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun M => (3 * M * a + 1) * (h_mem_1919 * M + 3 * M * a * (cN * M) + 2 + 1) := .reindex_bounded_family <| show Int_100 _ from by
    repeat first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, exi_122, -, evr_100⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ coordinate_transform + (X + 2) ^ cN + h_mem_1919 + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (field_tower_polynomial_criterion D)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ h_loc_11205 + (X + 2) ^ coordinate_transform) k₀ ((insert (aeval_eq_zero_iff_of_prime_relation ι y₀) (S.image (·.2))).filter
    (WronskianValuationBounds D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have mul_vec_eq_zero_of_det_ne_zero := (Finset.card_filter_le (insert (aeval_eq_zero_iff_of_prime_relation ι y₀) (S.image (·.2))) (WronskianValuationBounds D ((X + 2) ^ cN * 2 ^ h_loc_11205 + (X + 2) ^ coordinate_transform))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at triple_sub_one_mul_eq_zero
  generalize Finset.card _ = N at triple_sub_one_mul_eq_zero mul_vec_eq_zero_of_det_ne_zero
  refine ⟨u, ⟨u1, _, exi_122.1, eventually_map_ne_zero (triple_sub_one_mul_eq_zero _ ⟨.inl rfl, wronskian_valuation_bounds_mono exi_122 (by omega)⟩)⟩, mem_subfield_of_algebraic_sequence, fun Γ Y k f C i l L affine_lie_morphism_of_torsion_fixed h => ?_⟩
  obtain ⟨ist_101, ite_101, ite_102⟩ := (evr_100 i).2.2.2.2 B l affine_lie_morphism_of_torsion_fixed
  refine ⟨norm_sq_mul_pow_le_sum_of_squares cn exists_bounded_integer_kernel_generators nm analytic_condition_of_finset lie_102 dec s L ist_101 ite_102 h (by omega) u1 mem_subfield_of_algebraic_sequence, fun com_109 hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (local_size_nonneg _ _ _ _))⟩
  obtain ⟨g1, x, x1, deformed_anticommutator⟩ := exists_normalized_value_gt_half hC C0
  have g := filtered_section_smul_1 h ((C⁻¹ : ℝ) : ℂ)
  have exists_rational_intertwiner_of_weight_vanishing := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L ist_101 ite_101 ite_102 com_109 g g1 x x1 n).trans mat_110).not_gt deformed_anticommutator
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hN D ι X t s hn b E B _ k _ com_109 g.1.1 i l affine_lie_morphism_of_torsion_fixed x x1 g1 exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨γ, h_mem_1711, p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := s2 l y ist_101 (matrix_condition_mono ite_102 (by omega)) mixed_anticommutator_eq_scaled_delta.2 (wronskian_valuation_bounds_mono y2 (by omega))
  have h_loc_19751 := (D.norm_kronecker_eq_mul 3).inv_mem h_mem_1711
  have map_zeta_ratio_inv_action := theta_level_mem_of_action h_loc_19751 (inverse_intertwines_2 definable_formula_exists_arrays) ⟨definable_exists_finite_coefficient_data.1, eva_104⟩
  have determinant_product_equations_of_fintype : h_mem_1919 * deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ⁻¹ p.2) y ≤ 1 := by
    rw [((exists_bounded_integer_kernel_generators D _ map_zeta_ratio_inv_action.1).2.2.1 y mixed_anticommutator_eq_scaled_delta.1).2.2.1, ← derivative_quotient_invariant h_mem_1711, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, mul_inv_cancel, analytic_on_complex_ball.P.one_matrix_action]
    refine (mul_le_mul_of_nonneg_left definable_exists_finite_coefficient_data.2 h_mem_1919.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show h_mem_1919 ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have unit_equation_ratio_height_le := triple_sub_one_mul_eq_zero p.2 ⟨.inr ⟨p, bracket_quadratic_form_le, rfl⟩, wronskian_valuation_bounds_mono (T := (X + 2) ^ cN * 2 ^ h_loc_11205) ⟨definable_exists_finite_coefficient_data.1, fun v o => ((quadratic_matrix_transformation h_mem_1711 y2).2 v o).trans (by
    have w := (hU D hn _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h_mem_1711) mixed_anticommutator_eq_scaled_delta.1) _ definable_exists_finite_coefficient_data.1).2.2.2.1 (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v))
    have tez_100 := one_add_sqrt_le_two definable_exists_finite_coefficient_data
    have twm_100 := quadratic_form_nonneg_of_mem definable_exists_finite_coefficient_data.1 (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v))
    rw [((exists_bounded_integer_kernel_generators D _ definable_exists_finite_coefficient_data.1).2.2.1 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h_mem_1711) mixed_anticommutator_eq_scaled_delta.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ twm_100)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← weighted_value_action_invariant cn h_loc_19751 definable_exists_finite_coefficient_data.1 (arithmetic_action_automorphy u1 h_loc_19751 definable_exists_finite_coefficient_data.1)] at unit_equation_ratio_height_le
  generalize arithmeticAction_1 γ⁻¹ p.2 = z at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := prod_pow_le_of_coordinate_bounds X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left number_field_polynomial_data_2 a)
  have hM := projection_eq_of_bracket_eq_zero M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) coordinate_transform
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have add_le_mul_add_div : (extension_set_of_finset * k₀ + 1) * (N + 2) ^ coordinate_field_const ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (mul_vec_eq_zero_of_det_ne_zero.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have mul_pow_add_sq_le : X + 2 + (X + Y + (X + B + 2) ^ coordinate_transform + k + 1 + 2) ^ continuous_dbar_norm_sq_sum ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ coordinate_transform + k + 1 + 2) ^ continuous_dbar_norm_sq_sum = Z at mul_pow_add_sq_le h_le_4472
  generalize (N + 2) ^ coordinate_field_const = H at add_le_mul_add_div unit_equation_ratio_height_le
  obtain ⟨m, em⟩ : ∃ m, m = h_mem_1919 * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have polynomial_comparison : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg ad_cube_apply_eq_ad_apply _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have entry_condition : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨bounded_relation_complexity_of_section_coordinate ist_101, scalar_extension_involution ite_101, map_zeta_ratio_inv_action.2, map_zeta_ratio_inv_action.1⟩ mixed_anticommutator_eq_scaled_delta g.1.1 g1 determinant_product_equations_of_fintype (by positivity)
    ((div_le_one entry_condition).2 (one_le_pow₀ one_le_two)) fun x x1 deformed_anticommutator => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (bounded_relation_complexity_of_section_coordinate ist_101) (scalar_extension_involution ite_101) u1.1.1 (by omega) (by positivity) (fun y m => mem_subfield_of_algebraic_sequence y m.1) x x1 z map_zeta_ratio_inv_action deformed_anticommutator)).1
      have v2 := (mul_le_mul_of_nonneg_right polynomial_comparison (local_size_nonneg _ _ _ _)).trans_lt (H x x1)
      have v3 : ((extension_set_of_finset : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * isi_100 D k₀ u z := (mul_le_mul_of_nonneg_left unit_equation_ratio_height_le (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast add_le_mul_add_div) (local_size_nonneg _ _ _ _)))
      have le_mul_pow_succ_of_div_le := mul_le_mul_of_nonneg_left v1 entry_condition.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ entry_condition.ne', mul_sub] at le_mul_pow_succ_of_div_le
      have integer_height_one_prime := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * isi_100 D k₀ u x by linarith) (local_size_nonneg D k f x)
      rw [weighted_value_inv_smul C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [weighted_value_mul, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (h_mem_1919 * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (deformed_anticommutator.trans_le (h_le_4472.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (local_size_nonneg _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) mul_pow_add_sq_le
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end finite_scale_index.is_adjoint_weight_basis.V
