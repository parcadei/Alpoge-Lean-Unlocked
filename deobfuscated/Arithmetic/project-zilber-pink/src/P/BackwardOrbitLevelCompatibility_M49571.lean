import P.EigenvalueValuationEqOfIntegralLeftMul_M02963
import P.PartialDerivativeRelations_M10005
import P.ComplexMatrixReductionConsequences_M04322

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 theta_transformation_law_1)
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem integral_extension_of_frame (f : Frame) : integral_extension_condition_3 := finite_bound_of_coefficient_norm f.coefficient_norm_4 f.absolute_value_compatibility_15 (is_term_conditional_prod f.coefficient_norm_4)
theorem extend_with_witnesses_of_frame (f : Frame) : extend_with_witnesses := pow_ratio_bounds_of_mul_eq f.absolute_value_compatibility_15 f.intermediate_field_differential f.ring_condition_5 (integral_extension_of_frame f) (MatrixSubmoduleGeometry.differential_extension_of_lie_comparison MatrixSubmoduleGeometry.uniform_lie_comparison_holds)
theorem valuation_normalization_of_frame (f : Frame) : valuation_normalization_condition := determinant_bounds_of_local_subgroups f.trace_nondegenerate f.intermediate_field_differential_1 MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action
theorem integrality_of_frame (f : Frame) : coordinate_algebra_intermediate_integrality := T.continuous_polynomial_of_lie_reduction f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates f.trace_nondegenerate f.polynomial_continuity_10 f.normalizer_reduction_1 f.polynomial_matrix_data_4
theorem matrix_polynomial_identity_1 : MatrixSubmoduleGeometry.polynomial_identity_property_1 := MatrixSubmoduleGeometry.Z.determinant_product_equations_of_fintype MatrixSubmoduleGeometry.intertwine_and_conjugate_hom MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action
theorem matrix_integral_polynomial_hypothesis : MatrixSubmoduleGeometry.integral_polynomial_hypothesis := MatrixSubmoduleGeometry.integral_polynomial_hypothesis_of_aux_conditions MatrixSubmoduleGeometry.uniformized_torsion_subgroup_1 MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action matrix_polynomial_identity_1 MatrixSubmoduleGeometry.finite_matrix_subspace_property MatrixSubmoduleGeometry.e2 (MatrixSubmoduleGeometry.spe_100 matrix_submodule_property_2 MatrixSubmoduleGeometry.valuation_bound_of_zero_free_polydisc) (MatrixSubmoduleGeometry.finite_prime_condition_of_max_valuation_diff MatrixSubmoduleGeometry.valuation_bound_of_zero_free_polydisc MatrixSubmoduleGeometry.intertwine_and_conjugate_hom MatrixSubmoduleGeometry.map_bilinear_expression)

theorem projective_point_field_condition_mono_1 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : MatrixSubmoduleGeometry.projective_point_field_condition U X) (le : X ≤ Y) : MatrixSubmoduleGeometry.projective_point_field_condition U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem number_field_matrix_reduction_1 : arithmetic_matrix_condition_8 := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have count_le_succ_height_mul_pi := f.trace_nondegenerate
  have lie_normalizer_reduction_1 := f.normalizer_reduction_1
  have finite_bound_of_coefficient_norm := integral_extension_of_frame f
  have d0 := MatrixSubmoduleGeometry.adjoin_right_coordinate_eq_one
  have d3 := MatrixSubmoduleGeometry.D.incompatible_normalized_graphs
  have g2 := prod_ratio_le_of_pointwise_le f.coefficient_norm_4 f.differential_field_condition_13 MatrixSubmoduleGeometry.pair_eq_code_of_equality
  have lift_compatibility_of_intertwining := lift_compatibility_of_intertwining lie_normalizer_reduction_1 f.module_condition_2 finite_bound_of_coefficient_norm
  have continuous_polynomial_of_lie_reduction := integrality_of_frame f
  refine backward_orbit_mono (polynomial_backward_orbit_and (f.absolute_value_compatibility_15 g c c0) (extend_with_witnesses_of_frame f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, polynomial_bound_of_joint_filtration⟩ := polynomial_bound_of_joint_filtration f.integral_polynomial_data_1 (MatrixSubmoduleGeometry.coordinate_reduction_map MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g _ c 𝒯 B c0
  obtain ⟨κ, determinant_bounds_of_local_subgroups⟩ := valuation_normalization_of_frame f g c c0
  obtain ⟨a, integral_polynomial_hypothesis_of_aux_conditions⟩ := matrix_integral_polynomial_hypothesis (power_series_order_ideal g)
  obtain ⟨c', c1, determinant_product_equations_of_pos⟩ := f.integral_polynomial_data_1 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := weighted_norm_bound.logarithmic_size_estimate (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (power_series_order_ideal g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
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

theorem backward_orbit_level_compatibility (base : absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (le_one_sub_inv_mul : height_condition) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (d : integral_extension_condition_3) (g : ℕ) : ThresholdIndexedPath fun M => ∀ (τ : WittCoordinateLift g) k σ, GeneratedFunctionAlgebra M k τ →
    ThetaLevelHypotheses k σ → ∃ u, GaloisLevelCompatibility σ τ τ u ∧ congruent_at_prime (2 * M) (u (2 * M)) 1 := by
  have c2 := MatrixSubmoduleGeometry.differential_extension_of_lie_comparison MatrixSubmoduleGeometry.uniform_lie_comparison_holds
  refine backward_orbit_mono (polynomial_backward_orbit_and (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨number_field_polynomial_data_2, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
