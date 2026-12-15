import P.IntegralValuationPresentation_M93984
import P.UniformBoundAtTranscendentalPlace_M95135
import P.IndependenceBoundsOfModelLiftingJump_M32754
import P.ValuationHullHypotheses_M41856
import P.RationalMatrixBoundBase_M40064
import P.UniformValuationBounds_M17933

open UniformBounds_1.Top

namespace ProjectiveVarieties_1.B

theorem arithmetic_atlas_hypotheses : ArithmeticAtlasHypotheses :=
  have o := padic_complex_valuation_partial_deriv
  have u := uniform_dehomogenization_bounds_hold
  have q := level_displacement
  have y := smooth_resolution_principles
  have z := smooth_hypersurface_estimates
  have l := radical_ideal_criterion
  have w := W.effective_reduction_bounds
  have e := E.effective_height_transfer.primitive_recursive
  have h_loc_24332 := y.resolve z
  have h_loc_14923 := y.projective_valuation_data z o.smooth_hypersurface_condition_1
  have h_loc_19346 := y.continuity_of_operator_compatibility z (q.null o) (y.exp_bound_of_dedekind z)
  have h_loc_7512 := y.analytic_of_continuity (q.finset_of_reduction o) (q.valuation_of_reduction_atlas o) (y.exp_bound_of_dedekind z)
    (y.continuity_of_log_bound z (y.relative_characters z (y.real_bound_of_dedekind z) (y.nonnegative_bound_of_dedekind z))) (y.continuity_of_dedekind z)
  have h_loc_2358 := q.mem_range_of_mem_all_dvr o
  have h_loc_4650 := q.projective_module_condition o u
  have h_loc_5418 := q.projective_integrality o u h_loc_4650
  have h_loc_22819 := q.integral_of_derivation_valuation_bounds o u h_loc_2358 h_loc_4650 h_loc_5418
  have h_loc_19244 := q.rings o
  have h_loc_3170 := q.bound_in_genus o u
  have h_loc_20186 := q.product o u h_loc_3170
  have hRoot := q.root o u
  have h_loc_10034 := q.integral_of_reduction o
  have h_loc_4852 := q.ring_condition_of_reduction o
  have h_loc_21251 := q.finite_ring_of_reduction o
  have h_loc_3650 := q.frobenius_lift_approximation o
  have h_loc_13026 := q.exists_injective_partition_area_formula o
  have h_loc_622 := q.null o
  have h_loc_146 := q.exists_finsupp_finite_place_exponents o
  have h_loc_4715 := q.polynomial_of_marked_subalgebras o h_loc_146
  have h_loc_3498 := q.intermediate_field_of_compatibility o h_loc_13026 h_loc_622 h_loc_4715
  have h_loc_8832 := q.finset_of_reduction o
  have h_loc_2665 := q.valuation_of_reduction_atlas o
  have h_loc_729 := q.polynomial_property_of_reduction o h_loc_2665
  have h_loc_1132 := q.subset_chains o
  have h_loc_7509 := q.connected o
  have h_loc_15756 := q.bounded o h_loc_8832 h_loc_729 h_loc_1132 h_loc_7509 h_loc_19346
  have h_loc_16878 := q.matrix_condition_of_geometry o h_loc_1132
  have h_loc_11333 := q.matrix_condition_of_polynomial_data o h_loc_8832 h_loc_729 h_loc_1132
  have h_loc_10814 := q.complexify_polynomial o
  have h_loc_25049 := q.finite_matrix_of_reduction o
  have h_loc_18607 := q.locally_constant_of_closed_fibers o h_loc_8832 h_loc_2665 h_loc_7512
  have h_loc_22129 := q.line o h_loc_8832 h_loc_729 h_loc_2665 h_loc_1132 h_loc_7512
  have h_loc_4703 := q.finite_ring_of_geometry o h_loc_1132
  have h_loc_8758 := q.valuation_of_discriminant_bound o h_loc_19244 h_loc_1132 h_loc_18607 h_loc_22129 h_loc_4703 h_loc_25049
  have h_loc_19340 := q.valuation_condition_of_matrix_1 o h_loc_10814 h_loc_25049 h_loc_8758
  have h_loc_862 := q.curve_field_twist_criterion o u
  have h_loc_3800 := q.valuation_field_of_reduction o
  have h_loc_15031 := q.finite_field_of_reduction o
  have la := w.exists_bihomogeneous_coordinates o e
  have pow_100 := w.valuation_submodule_of_reduction o e la (w.field_condition_of_witt_action o e la (w.degBound o e) (w.valuation_polynomial_spec o e)
    (w.position o e (E.conductor_level_reduction.ideal_field_condition_2 o E.effective_height_transfer)) (w.eventually_filtration_succ_eq o e))
  have eventually_one_le_weighted_norm_sq := w.cut o e la (w.ideal_condition_of_reduction o e)
  ⟨o, u, h_loc_22819, h_loc_19244, h_loc_20186, hRoot, h_loc_10034, h_loc_4852, h_loc_21251, h_loc_24332, h_loc_3650, h_loc_3498,
    h_loc_8832, h_loc_729, h_loc_1132, h_loc_15756, h_loc_14923, h_loc_16878, h_loc_11333, h_loc_19340, h_loc_862,
    h_loc_2358, h_loc_4650, h_loc_5418, h_loc_3800, h_loc_15031,
    l.equivariant_descent o.sat o.gen o.cramer o.radical o.finite_field_condition_9 o.common_zero_eq_zero o.solutions o.reg
      (l.finite_field_of_equivariant_map o.gen o.radical o.local_ratio_and_ne_zero o.common_zero_eq_zero o.solutions o.reg), SmoothHypersurfaces_1.radical_properties.glue, SmoothHypersurfaces_1.period_valuation_condition_holds, la,
    eventually_one_le_weighted_norm_sq, pow_100, w.order o e, w.ideal_condition_of_weight_cut o e la pow_100 eventually_one_le_weighted_norm_sq (w.generator o e h_loc_21251 (w.order o e)), uniform_differential_measure_bound, theta_integrality, uniform_bounds_analytic_polynomial_bound, finite_type_property_holds,
    uniform_algebra_bound, uniform_polynomial_elimination_condition, general_position_analytic_theorem, fun k K _ c _ _ _ g => UniformBounds_1.ValuationFamily.uniform_valuation_bounds dehomogenization_coefficients uniform_algebra_bound uniform_finite_group_bound uniform_matrix_independence uniform_algebraic_bound k K c g⟩

end ProjectiveVarieties_1.B
