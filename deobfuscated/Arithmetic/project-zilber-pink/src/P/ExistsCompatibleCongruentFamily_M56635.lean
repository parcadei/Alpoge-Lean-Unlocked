import P.ExistsFractionOfAdjoinEq_M14286
import P.ArithmeticRelationOfHeightHypotheses_M74978
import P.ExistsColumnChoiceForDetProduct_M60792
import P.FiniteIndexSpanMono_M45632
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem intermediate_field_matrix_of_finiteness (height_one_prime_weight : PolynomialMatrix_4.analytic_height_condition_2) : MatrixSubmoduleGeometry.matrix_extension_condition :=
  have h := complex_matrix_reduction_consequences
  have c2 := h.submodule_geometry_condition h.hA1
  MatrixSubmoduleGeometry.field_condition_of_matrix_criterion h.analytic_geometry MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 intermediate_field_matrix_condition_holds_2 height_one_prime_weight (h.double_block_equiv_1 h.matrix_submodule_geometry h.hR1) (MatrixSubmoduleGeometry.intermediate_field_matrix_criterion (MatrixSubmoduleGeometry.field_matrix_bound_of_curve_estimates h.hA1 (h.finite_group_eq h.hA1 (h.complex_derivative_eq h.hA2)
    (h.matrix_submodule_bound h.hB1 h.submodule_independence h.finite_module_eq h.finsupp_identity) h.integral_finset c2 (h.analytic_continuity_24 h.analytic_geometry c2) h.residue_submodule_spec_1) (h.submodule_geometry_eq h.hA1 (h.matrix_submodule_law h.matrix_differential_eq)) (h.submodule_geometry h.hA1)) h.matrix_submodule_geometry)
    (MatrixSubmoduleGeometry.finite_matrix_of_valuation_bound h.matrix_submodule_geometry h.hR1)
theorem module_bound_of_polynomial_matrix (f : Frame) (height_one_prime_weight : PolynomialMatrix_4.analytic_height_condition_2) : number_field_matrix_extension := by
  intro g M R₀ G
  have count_le_succ_height_mul_pi := f.trace_nondegenerate
  have lie_normalizer_reduction_1 := f.normalizer_reduction_1
  have finite_bound_of_coefficient_norm := integral_extension_of_frame f
  have d0 := MatrixSubmoduleGeometry.adjoin_right_coordinate_eq_one
  have d3 := MatrixSubmoduleGeometry.D.incompatible_normalized_graphs
  have g2 := prod_ratio_le_of_pointwise_le f.coefficient_norm_4 f.differential_field_condition_13 MatrixSubmoduleGeometry.pair_eq_code_of_equality
  have lift_compatibility_of_intertwining := lift_compatibility_of_intertwining lie_normalizer_reduction_1 f.module_condition_2 finite_bound_of_coefficient_norm
  have continuous_polynomial_of_lie_reduction := integrality_of_frame f
  obtain ⟨hB₀, β⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, h_arg_13401, B, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  have hM := G.field_tower_polynomial_criterion.1
  have g1 := equivariant_coordinate_lift f.ring_condition_5 finite_bound_of_coefficient_norm (MatrixSubmoduleGeometry.differential_extension_of_lie_comparison MatrixSubmoduleGeometry.uniform_lie_comparison_holds) hM G.field_tower_polynomial_criterion.2.1 B G.exists_independent_descent
  have polynomial_bound_of_joint_filtration := polynomial_matrix_module_theorem g M R₀ G
  rw [← aeval_tower_eq_eval_map] at polynomial_bound_of_joint_filtration ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.field_tower_polynomial_criterion.2.1
  obtain ⟨κ, h_le_6287, determinant_bounds_of_local_subgroups⟩ := matrix_condition_of_trace count_le_succ_height_mul_pi (analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 count_le_succ_height_mul_pi) g c c0 R₀ hB₀ β h_arg_13401
  obtain ⟨a, h_le_977, integral_polynomial_hypothesis_of_aux_conditions⟩ := intermediate_field_matrix_of_finiteness height_one_prime_weight (power_series_order_ideal g) _ (hB₀.E 1) (PolynomialMatrix_4.card_order_ideal_le hB₀ β)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  obtain ⟨c', h_le_4920, c1, determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c c0 R₀ hB₀ β h_arg_13401
  obtain ⟨C, assemble_modular_levels⟩ : ∃ C : ℝ, C = PolynomialMatrix_4.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_le_8825, hn⟩ : ∃ n : ℕ, n ≤ PolynomialMatrix_4.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨PolynomialMatrix_4.E 4 R₀ + PolynomialMatrix_4.E 2 R₀,
    PolynomialMatrix_4.con_101 (k := 4) hB₀ ((PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl).add (PolynomialMatrix_4.Le.le_of_index_le le_rfl (by decide))), by
      rw [assemble_modular_levels, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl h_le_4920⟩
  rw [← assemble_modular_levels] at polynomial_bound_of_joint_filtration
  obtain ⟨e, h_le_4047, he⟩ := scale_growth_condition.logarithmic_size_estimate (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact is_admissible_matrix.scale_growth_condition.analytic_at_matrix_of | apply is_admissible_matrix.scale_growth_condition.const | apply is_admissible_matrix.scale_growth_condition.add | apply is_admissible_matrix.scale_growth_condition.mul | apply is_admissible_matrix.scale_growth_condition.pow) | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))
  refine ⟨2 * e, (PolynomialMatrix_4.con_101 (k := 14) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), ?_⟩
  clear β h_arg_13401 h_le_6287 h_le_977 h_le_4920 h_le_8825 h_le_4047 hB₀ assemble_modular_levels aeval_tower_eq_eval_map G
  intro τ k η hr hk hh
  have blo_104 := polynomial_bound_of_joint_filtration τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (continuous_polynomial_of_lie_reduction g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (count_le_succ_height_mul_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (finite_bound_of_coefficient_norm g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_imaginary_unit m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.1 g (valuation_bound_mapped_linear_sum g τ hk.1)) hI eta_pos (fun c => by
    have : (s • finite_place_chordal_distance_properties.complex_series_value τ) (MatrixSubmoduleGeometry.mat_110 c) = s * number_field_evaluation_estimate (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [number_field_evaluation_estimate, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixSubmoduleGeometry.mat_110]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_loc_19278 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := integral_polynomial_hypothesis_of_aux_conditions _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (finite_bound_of_coefficient_norm g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (blo_104 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((lie_normalizer_reduction_1 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-complex_of_rooted_direction_system τ) _ _ t0).2.2 _ _ ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.2 _ _ fun σ hσ N is_compatible_lie_extension => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have exists_monic_division_degree_bound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (lift_compatibility_of_intertwining g σ τ u N mk is_compatible_lie_extension).1, fun ψ h i j => exists_monic_division_degree_bound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((lift_compatibility_of_intertwining g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => exists_monic_division_degree_bound.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (pow_le_pow_mul_of_le_pow_1 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have index_weight := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he index_weight
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have evr_100 : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have blm_100 := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (power_series_order_ideal g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2 by linarith) a
  have def_100 := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans blm_100) 2) κ
  replace blo_104 := fun i j => (blo_104 i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans evr_100)
  have par_102 : witt_lift_scale τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |complex_of_rooted_direction_system τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((determinant_product_equations_of_pos τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (blo_104 (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have projection_eq_of_bracket_eq_zero : 0 ≤ (x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a := by positivity
  have transpose_mul_form_eq_form_mul : 0 ≤ ((x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [blo_104 i j], by linarith, projective_point_field_condition_mono_1 S (by linarith), 𝔩, hl,
    projective_point_field_condition_mono_1 ((determinant_bounds_of_local_subgroups 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem exists_compatible_congruent_family (le_one_sub_inv_mul : height_condition) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (d : integral_extension_condition_3) {g M : ℕ} (g_of_lefschetz_and_symmetric_operators : PointedDifferentialAlgebra.PairedRepresentationBounds g M) : ∀ (τ : WittCoordinateLift g) k σ, GeneratedFunctionAlgebra M k τ →
    ThetaLevelHypotheses k σ → ∃ u, GaloisLevelCompatibility σ τ τ u ∧ congruent_at_prime (2 * M) (u (2 * M)) 1 := by
  have c2 := MatrixSubmoduleGeometry.differential_extension_of_lie_comparison MatrixSubmoduleGeometry.uniform_lie_comparison_holds
  obtain ⟨_, 𝒯, ⟨hM, number_field_polynomial_data_2, -⟩, -, B, -, a1⟩ := g_of_lefschetz_and_symmetric_operators
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_one_div_is_primitive_root (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_eq_zero_or_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelGeometry.congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_319, h⟩ := mk.val
  replace h : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ * number_field_evaluation_estimate M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [period_action_zero] at p
    rw [theta_series_coordinate_formula d hk.1, theta_series_coordinate_formula d mk.tgt, ← complex_series_rational_argument d hk.1, h M _ (by positivity) dvd_rfl, complex_series_rational_argument d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * number_field_evaluation_estimate M τ c₀ / σ (number_field_evaluation_estimate M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_319 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [tangent_minor_cross_identity, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_loc_13857 := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2)) (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2))
  have analytic_complexity_bound : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible _ _ (by positivity) analytic_complexity_bound)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd analytic_complexity_bound u1))
  have mk' := (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk ((le_one_sub_inv_mul g).2 γ τ' mk.tgt h_loc_13857)
  obtain h | h := B.symplectic_phase_eq γ hγ
  · exact ⟨_, mk', by simpa only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one] using h⟩
  · have := (le_one_sub_inv_mul g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(exists_square_decomposition_of_quartic g).1 (-1), show exists_derivation_over_algebraic_extension (-1 : upper_half_plane_relation g ℤ) = -1 from (MatrixSubmoduleGeometry.matrix_bound_neg 1).trans (congrArg _ MatrixSubmoduleGeometry.det_bound_one),
      ((exists_square_decomposition_of_quartic g).2.2.1 _).2] at this
    exact ⟨_, (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one, congruent_iff_reduction_eq_1.1 h, map_neg, neg_mul_neg]⟩
end is_admissible_matrix.complex_span_of_rational_vectors
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem prime_subgroup_of_extension : Ext → polynomial_model_bound := by
  intro ⟨f, _, _, scaled_det_eq_of_mem_span, _, b, exists_independent_descent⟩ g M g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 R₀ hB₀ β β'
  have d := integral_extension_of_frame f
  have g1 := exists_compatible_congruent_family f.ring_condition_5 f.hL2 d g_of_lefschetz_and_symmetric_operators
  have g2 := exists_compatible_congruent_family f.ring_condition_5 f.hL2 d valuation_derivation_estimate_1
  obtain ⟨_, _, ⟨hM, number_field_polynomial_data_2, -⟩, -, -, -, -⟩ := g_of_lefschetz_and_symmetric_operators
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := valuation_derivation_estimate_1
  obtain ⟨C, h_le_6287, integral_base_of_positive_level⟩ := T.modular_condition_of_indicator_product f.hL2 d (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_6287
  refine ⟨8 * (M ^ 2) ^ 2 * C, (PolynomialMatrix_4.con_101 (k := 2) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun τ k hk => ?_⟩
  clear β β' h_le_6287 hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := exists_extension_containing_root k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := integral_base_of_positive_level τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (upper_half_plane_action · τ) MatrixSubmoduleGeometry.det_bound_one).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le wed_100 σ hσ N is_compatible_lie_extension n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (scaled_det_eq_of_mem_span.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := exists_independent_descent.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N is_compatible_lie_extension n => complex_series_coefficient_identity b.2.1 mk (N := N) is_compatible_lie_extension n
  simp only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at H
  obtain ⟨constraint_indicator_product, joint_observable_filtration, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ number_field_polynomial_data_2) τ hk.1
  have : ∀ j, ∃ l : power_series_order_ideal g → ℤ, (elliptic_quotient_parameter T')ᵀ j = vᵀ j + mixed_monomial_coordinate l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : is_admissible_matrix.is_projective_tensor_power g r ℝ, v *ᵥ mixed_monomial_coordinate (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, mixed_monomial_coordinate, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (exi_113 M τ (vᵀ j) a) = s * exi_113 M τ ((elliptic_quotient_parameter T')ᵀ j + mixed_monomial_coordinate c) a := fun a => by
      obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 u1
      rw [matrix_group_data_comparison, matrix_group_data_comparison, is_algebraic_of_mem_adjoin_1, is_algebraic_of_mem_adjoin_1, h, period_uniformization_eq ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, MatrixSubmoduleGeometry.dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (constraint_indicator_product (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := joint_observable_filtration ((elliptic_quotient_parameter T')ᵀ j + mixed_monomial_coordinate c) (vᵀ j) ⟨s * exi_113 M τ (vᵀ j) a / σ (exi_113 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (wed_100 j i a)
        rw [← matrix_group_data_comparison, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [mixed_monomial_coordinate]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N is_compatible_lie_extension n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [is_admissible_matrix.eval_product_coeff_relation, MatrixSubmoduleGeometry.eval_product_coeff_relation, ofReal_div, ofReal_ofNat] using (lift_compatibility_of_intertwining f.normalizer_reduction_1 f.module_condition_2 d g σ τ u₀ N mk₀ is_compatible_lie_extension).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, mixed_monomial_coordinate, show ∀ j, elliptic_quotient_parameter T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end is_admissible_matrix.complex_span_of_rational_vectors
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1 integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_bound_of_prime_subgroup : Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → galois_equivariant_correspondence_growth.lifted_coordinate_height_difference_bound → norm_bound_galois_field_condition → number_field_matrix_height → ThetaDivisionTower → bounded_extension_for_arithmetic_projector → number_field_matrix_bound_9 → number_field_matrix_extension → polynomial_model_bound → bounded_rational_tensor_realization → number_field_matrix_descent_1 := by
  intro ⟨f, map_ring_bifiltration_exp_mul_exp, _, scaled_det_eq_of_mem_span, _, b, _⟩ h0 h1 n1 eventually_residue_span_bound eval_sum_elim_eq_algebra_map_mul pt dg partial_derivative_relations eval_sum_smul_basis gp c1 g M b₀ ⟨G, lo, g_of_lefschetz_and_symmetric_operators, valuation_derivation_estimate_1⟩ r R₀ h_loc_2897 β'
  have hB₀ := (PolynomialMatrix_4.prime_power_window_bounds G).1.mono h_loc_2897
  have h_loc_12899 := (PolynomialMatrix_4.prime_power_window_bounds G).2.trans h_loc_2897
  have h_loc_18774 := G.le.1.trans h_loc_2897
  obtain ⟨M0, number_field_polynomial_data_2, -⟩ := G.field_tower_polynomial_criterion
  obtain ⟨e₁, h_le_6287, eval_sum_smul_basis⟩ := eval_sum_smul_basis g M b₀ G
  replace h_le_6287 := h_le_6287.trans (PolynomialMatrix_4.bound_mono_right 15 h_loc_2897)
  obtain ⟨C, h_le_977, gp⟩ := gp g M g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 R₀ hB₀ h_loc_12899 h_loc_18774
  obtain ⟨C₀, C0, h_mem_358, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : WittCoordinateLift g, Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + witt_lift_scale τ))) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 h_loc_2897, lo⟩
  generalize (1 / N.dist_le_of_rare_residue_error g : ℝ) = c at eval_sum_smul_basis lo ⊢
  obtain ⟨m, e₂, h_le_4920, h_le_8825, eval_sum_elim_eq_algebra_map_mul⟩ := eval_sum_elim_eq_algebra_map_mul (power_series_order_ideal g) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  obtain ⟨e₃, h_le_4047, dg⟩ := dg (power_series_order_ideal g) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_4920 h_le_8825 h_le_4047
  obtain ⟨e₄, h_le_2691, partial_derivative_relations⟩ := partial_derivative_relations (power_series_order_ideal g) M (m * r) number_field_polynomial_data_2 M0 _ (hB₀.E 4) (PolynomialMatrix_4.con_101 (k := 3) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.exists_alg_hom_of_relations _ h_loc_18774) (PolynomialMatrix_4.con_101 (k := 3) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  obtain ⟨e₅, h_le_8009, c1⟩ := c1 g r m _ (hB₀.E 3) (PolynomialMatrix_4.exists_alg_hom_of_relations _ h_loc_12899) (PolynomialMatrix_4.exists_alg_hom_of_relations _ β') h_le_4920
  obtain ⟨c₁, h_loc_7782, n1⟩ := n1 (power_series_order_ideal g) M number_field_polynomial_data_2 M0 _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.exists_alg_hom_of_relations _ h_loc_18774)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_2691 h_le_8009 h_loc_7782
  obtain ⟨A₀, h_arg_5894, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ PolynomialMatrix_4.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (PolynomialMatrix_4.le_iterated_bound 2 h_mem_358) h_loc_7782⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (power_series_order_ideal g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, h_ne_zero_720, he⟩ := scale_growth_condition.differential_elimination_bound (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst int_109 hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact is_admissible_matrix.scale_growth_condition.analytic_at_matrix_of | apply is_admissible_matrix.scale_growth_condition.const | apply is_admissible_matrix.scale_growth_condition.add | apply is_admissible_matrix.scale_growth_condition.mul | apply is_admissible_matrix.scale_growth_condition.pow) | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))
  refine ⟨e, h_ne_zero_720, fun T k X ⟨hT, hr, wed_100, _⟩ ⟨_, coordinate_bound_of_growth, rational_box_approximation_of_definable_1, rk, dX, hX⟩ => ?_⟩
  clear β' h_loc_12899 h_loc_18774 h_mem_358 h_ne_zero_720 h_le_6287 h_le_977 h_le_4920 h_le_8825 h_le_4047 h_le_2691 h_le_8009 h_loc_7782 h_arg_5894 hB₀ g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 G h_loc_2897
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace int_109 := congrFun int_109 X
  replace he := he X
  beta_reduce at hp hδ hβ int_109 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have dot_product_singleton_words : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ number_field_polynomial_data_2
  have d := integral_extension_of_frame f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N is_compatible_lie_extension power_growth_estimate_of_le_pow y => matrix_group_data_comparison N _ y ▸ (b.1 g N is_compatible_lie_extension power_growth_estimate_of_le_pow _ hr.1).1 y
  simp only [matrix_group_data_comparison] at co
  have z0 : ∀ v : is_admissible_matrix.is_projective_tensor_power g r ℝ, v *ᵥ mixed_monomial_coordinate 0 = 0 := fun v => by simp [show mixed_monomial_coordinate (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have map_zeta_ratio_inv_action : ∀ (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) j, v *ᵥ mixed_monomial_coordinate (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, mixed_monomial_coordinate, Pi.single_apply]
  have nu : number_field_evaluation_estimate M (local_component_lifting T) = is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T)) M 0 := funext fun a => by
    rw [theta_series_coordinate_formula (integral_extension_of_frame f) hr.1]
    simp [is_algebraic_of_mem_adjoin_1, PeriodUniformization, exists_integral_adjoint_separator, product_coefficient_zero]
  have s0 := projector_data_of_proportional h0 h1 rk (ne M M0 dot_product_singleton_words 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeff_single_one_mul_2 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [diagonal_coordinate_eq] at coeff_single_one_mul_2
  have s1 := fun j => projector_data_of_proportional h0 h1 rk (ne M M0 dot_product_singleton_words ((elliptic_quotient_parameter T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (number_field_prime_condition_16.ex_pow_succ_ne_zero _) (coeff_single_one_mul_2 j)
  clear co coeff_single_one_mul_2 b scaled_det_eq_of_mem_span hT rk
  generalize local_component_lifting T = τ at *
  generalize elliptic_quotient_parameter T = v at *
  have hk : GeneratedFunctionAlgebra M k τ := ⟨hr.1, coordinate_bound_of_growth, rational_box_approximation_of_definable_1, fun a b => by rw [tangent_minor_cross_identity, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨evr_100, blm_100, def_100, 𝔩, hl, par_102⟩ := eval_sum_smul_basis τ k _ hr hk (arithmetic_point_of_height_bound h0 map_ring_bifiltration_exp_mul_exp hk (nu ▸ ne M M0 dot_product_singleton_words 0) dX (nu ▸ s0.2.1.trans hX))
  clear eval_sum_smul_basis
  have coordinate_components_invariant_1 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := eval_sum_elim_eq_algebra_map_mul _ _ p T'.cont_diff_and_polynomial_of_linear_generators d.1 (Nat.cast_nonneg _) (projective_point_field_condition_mono_1 def_100 coordinate_components_invariant_1)
  clear eval_sum_elim_eq_algebra_map_mul
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_le_6376 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : vanishes_on_lifts (finite_place_chordal_distance_properties.complex_series_value τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [MatrixSubmoduleGeometry.mat_110, exists_fraction_of_adjoin_eq]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (eventually_residue_span_bound.2 g τ hr.1) (a1 l).1 M0 dot_product_singleton_words
  have is_compatible_lie_extension : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, exists_square_decomposition_of_quartic, d2, r2⟩ := exists_common_finite_extension k₁ (b := β) (P := fun (i : Fin (m * r)) K => ArithmeticProjectorData K (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (extract_matrix_block (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (is_compatible_lie_extension i.divNat)
    obtain ⟨K₁, _, u1, mixed_anticommutator_eq_scaled_delta, tez_100⟩ := exists_extension_containing_root k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := is_compatible_lie_extension i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, mem_subfield_of_algebraic_sequence, twm_100, y2⟩ := dg _ _ _ K₁ _ _ T' (is_compatible_lie_extension _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, triple_sub_one_mul_eq_zero, analytic_tensor_entry, h_le_4472⟩ := dg _ _ _ K₂ _ _ T' (is_compatible_lie_extension _) fun σ hσ => G K₂ (u1.trans mem_subfield_of_algebraic_sequence) σ hσ 0
    rw [map_zeta_ratio_inv_action] at y2
    rw [z0] at h_le_4472
    refine ⟨K₃, inferInstance, analytic_tensor_entry.trans ((Nat.mul_le_mul_right _ (twm_100.trans (Nat.mul_le_mul_right _ tez_100))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (triple_sub_one_mul_eq_zero (mem_subfield_of_algebraic_sequence mixed_anticommutator_eq_scaled_delta)) (fun a b => triple_sub_one_mul_eq_zero (y2 a b)) h_le_4472 a b)⟩
    have := h_le_6376 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, power_growth_estimate_of_le_pow, -, polynomial_bound_by_sixth_power⟩ := n1 _ _ _ g T' (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (complex_vector_height (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have adjoint_conjugate_bracket_coordinates : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := partial_derivative_relations _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (extract_matrix_block (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => adjoint_conjugate_bracket_coordinates p (by omega) ((abs_neg _).trans_le ((evr_100 i j).trans coordinate_components_invariant_1))) s0.1 (adjoint_conjugate_bracket_coordinates X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have bracket_quadratic_form_le := (polynomial_bound_by_sixth_power _ ((power_growth_estimate_of_le_pow _).2 (s1 i.modNat).1)).1 _ (is_compatible_lie_extension i.divNat) (dvd_mul_left _ _)
      have definable_formula_exists_arrays := (polynomial_bound_by_sixth_power _ ((power_growth_estimate_of_le_pow _).2 s0.1)).1 _ (is_compatible_lie_extension i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 bracket_quadratic_form_le.1 definable_formula_exists_arrays.1).imp_right fun h => adjoint_conjugate_bracket_coordinates (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (power_series_order_ideal g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (power_series_order_ideal g))
      push_cast
      linarith [bracket_quadratic_form_le.2, definable_formula_exists_arrays.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (directional_quadratic_estimate_1 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (adjoint_conjugate_bracket_coordinates (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (blm_100.trans coordinate_components_invariant_1) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ exists_square_decomposition_of_quartic r2)
  obtain ⟨q, v₀, U, q0, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := c1 τ hr.1 v (fun l => extract_matrix_block (A l)) D ((Z + 2) ^ e₄ + δ) wed_100 (fun l => ⟨(a1 l).1.1,
    (h_le_6376 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have valuation_bound_polynomial_eval : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, projective_point_field_condition_mono_1 par_102 (coordinate_components_invariant_1.trans valuation_bound_polynomial_eval), projective_point_field_condition_mono_1 def_100 (coordinate_components_invariant_1.trans valuation_bound_polynomial_eval), q0, mixed_anticommutator_eq_scaled_delta.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), finite_index_span_condition_mono h_le_4472 he, distinguished_value_2⟩
end is_admissible_matrix.complex_span_of_rational_vectors
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (arithmetic_lie_lift OrthogonalMatrixSplitting complex_vector_height definable_coordinate_bounds ht TorusCoordinateRealization integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (period_endomorphism_algebra pairing_condition_of_abs_det_le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem exists_bounded_uniform_exponent (x : Ext) (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) (hq : PointedDifferentialAlgebra.upper_half_plane_action_complexity_bounds) {M R₀ : ℕ} (g_of_lefschetz_and_symmetric_operators : PointedDifferentialAlgebra.PairedRepresentationBounds g M) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (h_loc_18774 : M ≤ R₀) : ∃ a : ℕ, a ≤ PolynomialMatrix_4.E 4 R₀ ∧ ∀ (T : WittCoordinateLift (g + r)) (k : galois_equivariant_correspondence_growth.Equ_100) [NumberField k]
    y (γ : GermExpressionBound (g + r)) (X : ℕ), TorusCoordinateRealization M T k y → laurent_series_compatible γ → arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', witt_coordinate_height_condition M (arithmeticAction_1 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, h_le_6287, hq⟩ := hq g M g_of_lefschetz_and_symmetric_operators r R₀ hB₀ β β' h_loc_18774
  obtain ⟨_, _, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators
  have off := (x.b.2.2.2.2.1 g r M _ _ g_of_lefschetz_and_symmetric_operators).off
  refine ⟨(Fintype.card (is_admissible_complex_matrix g r M) + 1) * 3 ^ c, (PolynomialMatrix_4.con_101 (k := 3) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun T k _ y γ X ⟨hT, rational_box_approximation_of_definable_1, hy⟩ hγ hT' hX => ?_⟩
  clear β β' h_loc_18774 h_le_6287 hB₀
  have ne : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : ArithmeticProjectorData k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, rational_box_approximation_of_definable_1, rk⟩ ((x.scaled_det_eq_of_mem_span.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have frame_residual := (coordinate_vector_height_bound h0 (ne T hT) hy).1
  have evr_100 := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : galois_equivariant_correspondence_growth.NaturalScalarFamilyCondition (co M (arithmeticAction_1 γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ complex_vector_height (co M (arithmeticAction_1 γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have blm_100 := (I.coordinate_estimate_bound h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (is_admissible_complex_matrix g r M))
  refine ⟨frame_residual, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem number_field_of_matrix_bounds : Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → PointedDifferentialAlgebra.upper_half_plane_action_complexity_bounds → number_field_matrix_integrality → trace_exponential_degree_and_height_bounds → arithmetic_matrix_compatibility → rational_local_matrix_data_of_tensor_conditions → number_field_matrix_condition_7 → number_field_matrix_condition_40 → number_field_matrix_descent_1 → number_field_matrix_comparison_1 := by
  intro x h0 h1 hq number_field_condition_18 beta c2 exists_residue_relation_for_swap_matrix extension_submodule_condition submodule_condition_2 eva_110 g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, -, core_condition_22, linear_independence_eq, -⟩ := x.scaled_det_eq_of_mem_span
  obtain ⟨e₁, h_le_6287, eva_110⟩ := eva_110 g M b₀ lx r R₀ β β'
  obtain ⟨G, -, g_of_lefschetz_and_symmetric_operators, -⟩ := lx
  have hB₀ := (PolynomialMatrix_4.prime_power_window_bounds G).1.mono β
  have h_loc_12899 := (PolynomialMatrix_4.prime_power_window_bounds G).2.trans β
  have h_loc_18774 := G.le.1.trans β
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, -, -, -, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  rw [← aeval_tower_eq_eval_map] at eva_110
  obtain ⟨a, h_ne_zero_720, pr⟩ := exists_bounded_uniform_exponent x h0 h1 hq g_of_lefschetz_and_symmetric_operators hB₀ h_loc_12899 β' h_loc_18774
  obtain ⟨e₂, h_le_977, c2⟩ := c2 g r R₀ hB₀ h_loc_12899 β'
  obtain ⟨e₃, h_le_4920, beta⟩ := beta g M g_of_lefschetz_and_symmetric_operators r R₀ hB₀ h_loc_12899 β' h_loc_18774
  obtain ⟨e₄, h_le_8825, number_field_condition_18⟩ := number_field_condition_18 (r * r) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_8825
  obtain ⟨e₅, h_le_4047, submodule_condition_2⟩ := submodule_condition_2 g r R₀ hB₀ h_loc_12899 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (power_series_order_ideal g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, h_le_2691, he⟩ := scale_growth_condition.logarithmic_size_estimate (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW int_109 hY hp; beta_reduce; repeat' first | (with_reducible first | exact is_admissible_matrix.scale_growth_condition.analytic_at_matrix_of | apply is_admissible_matrix.scale_growth_condition.const | apply is_admissible_matrix.scale_growth_condition.add | apply is_admissible_matrix.scale_growth_condition.mul | apply is_admissible_matrix.scale_growth_condition.pow) | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))
  refine ⟨e, h_le_2691, fun T k _ y hy => ?_⟩
  clear β β' h_loc_12899 h_loc_18774 h_ne_zero_720 h_le_6287 h_le_977 h_le_4920 h_le_8825 h_le_4047 h_le_2691 hB₀ aeval_tower_eq_eval_map G
  obtain ⟨γ, hγ, hr⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨frame_residual, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, polynomial_expression_bound_of_action x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr frame_residual g_of_lefschetz_and_symmetric_operators red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticAction_1 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace int_109 := congrFun int_109 X
  replace hW := congrFun hW X
  beta_reduce at hp hY int_109 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, evr_100, blm_100, def_100, mU⟩ := eva_110 T' k' X hr hk
  clear eva_110
  rw [← hp] at evr_100 def_100
  replace blm_100 : ∀ i j, |v₀ i j| ≤ p := fun i j => (blm_100 i j).trans_eq (by exact_mod_cast hp.symm)
  have coordinate_condition_comp : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p def_100
  obtain ⟨n, n0, recursive_bound_iff_norm_le, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (finite_index_span_condition_mono def_100 (by omega))
    (matrix_product_mem_real_extension f.exponential_coordinates hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, transform_generated_degree, hK⟩ := exists_common_finite_extension k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * exists_bounded_homogeneous_matrix T' (projective_realization_bound q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := number_field_condition_18 K Z _ (Nat.cast_le.2 (transform_generated_degree.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta number_field_condition_18 hK transform_generated_degree
  obtain ⟨q', s₀, L, bracket_quadratic_form_le, d1, d2, d3, left_mul_linear_map⟩ := c2 (exists_bounded_homogeneous_matrix T' (projective_realization_bound q v₀)) W n n0 (by omega) (((ad_cube_apply_eq_ad_apply g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (projective_realization_re_bound hr q0 blm_100 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := extension_submodule_condition g r _ 𝔩 U L hl ⟨((f.exponential_coordinates g).2.2.2.2 _ hr.2.1.1).1.2.1, left_mul_linear_map.2.1, mU.1, left_mul_linear_map.2.2.1⟩
  obtain ⟨𝔢, h_arg_741⟩ : ∃ 𝔢 : Submodule ℚ (upper_half_plane_relation g ℚ), (𝔢 : Set (upper_half_plane_relation g ℚ)) = period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T')))), Set.ext fun a => (mem_period_algebra_iff_commutes f hr.2.1.1 a).symm⟩
  rw [← h_arg_741] at A2 s2
  refine submodule_condition_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (finite_index_span_mono_1 s1' coordinate_condition_comp) (finite_index_span_mono_1 s2 coordinate_condition_comp) (finite_index_span_condition_mono def_100 (by omega))
    (finite_index_span_condition_mono d3 (by omega)) q0 (by omega) bracket_quadratic_form_le (by omega) (fun i j => (blm_100 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [projective_realization_bound, bracket_quadratic_form_le.ne'] using left_mul_linear_map.1.apply i j
  · rw [arithmetic_lie_lift, witt_lie_lift_bot m1]
    exact (normalizer_inter_integral_realization core_condition_22 linear_independence_eq (analytic_projector_formula dot_product_singleton_words _ left_mul_linear_map.1) (exists_residue_relation_for_swap_matrix g r T' hr.1 _ U _ L mU left_mul_linear_map) A).trans (A2 _)
end is_admissible_matrix.complex_span_of_rational_vectors
end
