import P.ExistsNormReduction_M06179

noncomputable section
namespace w_arith.ValueGroupArithmetic.FilteredRationalSection
open w_arith.PolyValuations

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
variable {C : BlockMatrixModel K t} {μ π a δ s w b c r n Q : complex_function_subalgebra K t} (N : FilteredRationalSection C μ π a δ s w b c r n Q)
include N

theorem prime_specialization_of_uniformizer {j₀ : complex_function_subalgebra K t} (c₀ : PeriodGrowthBounds j₀) (h₀ : o153732 (C.p - j₀ * C.x * C.z) ≤ o153732 (μ ^ 2)) : ∃ e k l g L : complex_function_subalgebra K t,
    PeriodGrowthBounds e ∧ PeriodGrowthBounds k ∧ PeriodGrowthBounds l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ o153732 L ≤ max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ)) ∧
    o153732 (g ^ 2) ≤ o153732 L ∧ o153732 (e ^ 2 + μ) ≤ o153732 L ∧ o153732 (μ * π ^ 2 + e ^ 3) ≤ o153732 L := by
  have := N.integral_and_residue_independent; have := N.transfer_invariant_valuation_predicate; have := N.period_growth_1; have := N.bounded_weighted_family_estimate; have := N.cc; have := N.valuation_det_le_of_span; have := N.period_growth; have coordinate_valuation := N.coordinate_valuation
  have := N.ga; have := N.unit_configuration_condition; have := C.exists_uniform_factorial_threshold; have := C.exists_factorial_unit_threshold_of_std; have := C.gp
  have hμ := N.hμ
  have hE : o153732 (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg o153732 (by ring)).trans_lt (size_add_lt_of_lt (size_add_lt_of_lt N.hs
    ((mul_le_left_1 2 T).trans_lt (by rw [C.power_growth_estimate_of_le_pow]; norm_num))) ((mul_le_left_1 π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, arithmetic_analytic_parametrization_base_change, cl, ne, local_test_mul_left, padic_value_prime_zpow, ho⟩ := C.three_term_independence_criterion (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) coordinate_valuation
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := GradedFractionGenerators.coeff_eq_zero_of_quartic_relation (R.residue_difference_mem v) (N.derivation_residue_set R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.rho_sq_eq R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace local_test_mul_left := local_test_mul_left.trans_lt hE
  replace padic_value_prime_zpow := padic_value_prime_zpow.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have polynomial_coordinate_error : configuration_permutation_subgroup 2 g := by rw [← hg]; gg
  have polynomial_family_relation_of_det_bound : o153732 g < 1 := hg ▸ sub_lt_of_lt hE (size_add_lt_of_lt (size_add_lt_of_lt ((mul_le_left_1 _ _).trans_lt ne) ((mul_le_left_1 _ _).trans_lt local_test_mul_left))
    ((mul_le_left_1 _ _).trans_lt padic_value_prime_zpow))
  have sp : ∀ {x : complex_function_subalgebra K t} (m : ℕ), o153732 x < 1 → o153732 (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg o153732 (pow_succ _ m)).trans_lt ((mul_measure_le_right _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := sum_compl_max_nonneg (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := sum_compl_max_nonneg (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, extension_set_of_finset, eL⟩ := sum_compl_max_nonneg L1 L2
  rw [e1, e2] at eL
  have evr_100 := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have blm_100 := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have def_100 := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have par_102 := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, arithmetic_analytic_parametrization_base_change, cl, hg, le_of_not_gt fun hL => ?_, evr_100, blm_100, par_102⟩
  have padic_prime_ideal : o153732 L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 polynomial_family_relation_of_det_bound) (size_add_lt_of_lt (sp 1 ne) hμ)) (max_lt
    (size_add_lt_of_lt (size_add_lt_of_lt (size_add_lt_of_lt (sp 1 local_test_mul_left) (sp 1 padic_value_prime_zpow)) (sp 3 N.small)) ((mul_le_left_1 _ _).trans_lt hμ))
    (size_add_lt_of_lt ((mul_le_left_1 _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, exists_residue_unit_generator, rfl⟩ := extension_set_of_finset.coordinate_derivative_of_simple_root two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, dot_product_singleton_words⟩ := max_lt_iff.1 hL
  have p0 := (exists_finite_order_perturbation _).trans_lt m1
  have frame_residual := fiber_operator_ne_zero p0
  have ny : o153732 y < 1 := (positive_and_sq_eq_scaled_det (g := 1) (by rwa [one_pow, operator_one])).trans_eq operator_one
  obtain ⟨G, rfl, -, h_arg_5156⟩ := exists_residue_unit_generator.galois_prime_set_estimate (le_of_pow_le_pow two_ne_zero evr_100)
  replace polynomial_coordinate_error := h_arg_5156 2 polynomial_coordinate_error
  obtain ⟨i, h4, ci, -⟩ := extension_set_of_finset.galois_prime_set_estimate blm_100
  obtain ⟨j, h5, exists_alg_equiv_of_fixed_values, -⟩ := extension_set_of_finset.galois_prime_set_estimate def_100
  obtain ⟨x, hx, complex_of_rooted_direction_system, -⟩ := extension_set_of_finset.galois_prime_set_estimate par_102
  replace ci := ci (by cn)
  replace exists_alg_equiv_of_fixed_values := exists_alg_equiv_of_fixed_values (by cn)
  replace complex_of_rooted_direction_system := complex_of_rooted_direction_system (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, configuration_permutation_subgroup 3 y₀ ∧ configuration_permutation_subgroup 3 y₁ ∧
      o153732 (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < o153732 (y ^ 2) ∧ o153732 (e ^ 4) < o153732 (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) p0
    have f := fun {z : complex_function_subalgebra K t} (h : o153732 z < 1) => (hψ _).2 (extension_set_of_finset.weight_lt_of_boundary_bound frame_residual h)
    have g1 := f N.hπ
    have g2 := f ne
    have lift_compatibility_of_intertwining := f local_test_mul_left
    have level_subgroup_of_matrix_and_polynomial := f padic_value_prime_zpow
    have polynomial_bound_of_joint_filtration := f N.small
    have determinant_bounds_of_local_subgroups := f ny
    have continuous_polynomial_of_lie_reduction := (hψ _).2 (product_lt_square (positive_and_sq_eq_scaled_det m1) le_rfl)
    have matrix_bound_of_auxiliary_estimates := (hψ _).2 m1
    have local_valuation_bound_holds_2 := (hψ _).2 (product_lt_square (positive_and_sq_eq_scaled_det m1) (positive_and_sq_eq_scaled_det hn).le)
    have le_add_left_1 := (hψ _).2 hn
    have bracket_mem_second_step := (hψ _).2 dot_product_singleton_words
    have cross_difference_mem := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have le_one_sub_inv_mul := congrArg ψ h4
    have iterate_two_pow_le_ack := congrArg ψ h5
    have iterate_ack_le_higher_ack := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have iterate_ack_six_le_ack_eight := congrArg ψ N.hd
    have hierarchy_le_of_domain_vector := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates local_valuation_bound_holds_2 le_add_left_1 bracket_mem_second_step cross_difference_mem a0 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * matrix_bound_of_auxiliary_estimates
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * le_one_sub_inv_mul + ψ e * ψ i * g2 - ψ y * ψ i * continuous_polynomial_of_lie_reduction + matrix_bound_of_auxiliary_estimates⟩
    linear_combination ψ j₀ * char_two_polynomial_identity two a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight rfl hierarchy_le_of_domain_vector g1 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates local_valuation_bound_holds_2 le_add_left_1 bracket_mem_second_step + ψ Q ^ 4 * cross_difference_mem
  obtain ⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e2⟩ := N.period_growth_order_estimate (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) extension_set_of_finset m1 dot_product_singleton_words (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) (norm_pos_of_ne_zero_1 (pow_ne_zero 2 frame_residual))
      have g1 := (hψ _).2 (product_lt_square he (prime_linear_presentation_add hW.le (mul_le_left_1 (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (product_lt_square m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.exists_norm_reduction [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.integral_and_residue_independent, polynomial_coordinate_error, is_unit_det_of_mem_group, h_arg_1372⟩ extension_set_of_finset m1 g₀ g₁ hW
  choose d hd spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions using fun v => GradedFractionGenerators.theta_relations_of_base (R.residue_difference_mem v) (N.derivation_residue_set R v) (CompatibleValuationFamily.block_mem_lie_algebra_iff ci v) (CompatibleValuationFamily.block_mem_lie_algebra_iff exists_alg_equiv_of_fixed_values v) (CompatibleValuationFamily.block_mem_lie_algebra_iff complex_of_rooted_direction_system v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.exists_finite_level_representatives, N.reindex_sum_matrix, N.sum_mul_vec_smul] at a1
      rwa [mul_right_cancel₀ (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.exists_finite_level_representatives] at this)
  have hG' : R.Num_100 2 fun v => R.ρ v G := hG
  have hu1 : R.Num_100 3 fun v => R.ρ v u := hu
  have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
  have o' : R.Num_100 0 fun _ => 1 := (CompatibleValuationFamily.Num_100.common_zero_iff_of_span_eq PeriodGrowthBounds.tendsto_of_flat_valuation_transfer).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := CompatibleValuationFamily.exists_period_growth_bound (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o submodule_estimate_of_analytic_bounds hd 1 0 (by g_of_lefschetz_and_symmetric_operators o)
    (fun v d b => GradedFractionGenerators.valuation_sq_eq_one_of_small_one_add d b)
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by g_of_lefschetz_and_symmetric_operators o) fun v => by c2 (R.G v).two, integral_polynomial_hypothesis_of_aux_conditions v)
    (CompatibleValuationFamily.Num_100.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by g_of_lefschetz_and_symmetric_operators o)
      fun v => by c2 (R.G v).two, finite_prime_condition_of_max_valuation_diff v)
  obtain ⟨d1, c1, f1⟩ := ci.coordinate_derivative_of_simple_root two_pos
  obtain ⟨d2, h_loc_22604, f2⟩ := cd.coordinate_derivative_of_simple_root two_pos
  obtain ⟨d3, curve_point_vanishing_of_fiber_hypotheses, map_ring_bifiltration_exp_mul_exp⟩ := (cd.add exists_alg_equiv_of_fixed_values).coordinate_derivative_of_simple_root two_pos
  have h_le_391 := ho y G d1 d2 d3 exists_residue_unit_generator (left_ne_zero_of_mul (pow_two y ▸ frame_residual)) hg c1 h_loc_22604 curve_point_vanishing_of_fiber_hypotheses ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) map_ring_bifiltration_exp_mul_exp
    have le_one_sub_inv_mul := finite_prime_condition_of_max_valuation_diff v
    rw [hd' v] at le_one_sub_inv_mul
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 le_one_sub_inv_mul ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq_1 (by
      c2 (R.G v).two, le_one_sub_inv_mul + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.rho_sq_eq R v)))
  have le_one_sub_inv_mul : R.ρ R.root G ^ 2 = _ := finite_prime_condition_of_max_valuation_diff R.root
  rw [R.z h_le_391, zero_pow two_ne_zero] at le_one_sub_inv_mul
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := GradedFractionGenerators.coeff_eq_zero_of_quartic_relation (R.residue_difference_mem _) (N.derivation_residue_set R _) (CompatibleValuationFamily.block_mem_lie_algebra_iff ci _) (hd _) (add_mem (hd _) (CompatibleValuationFamily.block_mem_lie_algebra_iff exists_alg_equiv_of_fixed_values _)) le_one_sub_inv_mul.symm
  rw [determinant_product_equations_of_fintype, zero_add] at unit_equation_ratio_height_le
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (sp 1 h_le_391)
  · rw [h4]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (R.period_lt_one_of_vanishing _ ci _ map_zeta_ratio_inv_action)
  · rw [h5]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (R.period_lt_one_of_vanishing _ exists_alg_equiv_of_fixed_values _ unit_equation_ratio_height_le)
  · rw [hx]; exact extension_set_of_finset.weight_lt_of_boundary_bound frame_residual (R.period_lt_one_of_vanishing _ complex_of_rooted_direction_system _ (spe_100 R.root))

end w_arith.ValueGroupArithmetic.FilteredRationalSection
