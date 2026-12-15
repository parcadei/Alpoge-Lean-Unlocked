import Mathlib
import P.ObservableFiltrationHypotheses_M23450
import P.ProjectiveImageCriterion_M17425
import P.ValuationComparisonOfLinearForms_M96277
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem extension_of_matrix_hypotheses (c : SiegelGeometry.holds_for_admissible_forms.Core) (m : SiegelGeometry.holds_for_admissible_forms.ProjectiveImageCriterion) (G : ValuationGrowthHypotheses) (fl : ComplexMatrixIdentities) (coordinate_bound_of_growth : AdmissibleMatrixHypotheses) (fb : ComplexMatrixHypotheses) : Ext :=
  have h_loc_5741 : SiegelGeometry.holds_for_admissible_forms.dedekind_valuation_condition_1 := c.u1 
  have h_loc_17700 : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws := c.analytic_criterion h_loc_5741
  have h_loc_23629 : SiegelGeometry.holds_for_admissible_forms.analytic_continuity_condition_33 := c.polynomial_condition_after_extension h_loc_17700
  have h_loc_12406 : SiegelGeometry.holds_for_admissible_forms.analytic_extension_condition_41 := c.analytic_condition_after_extension h_loc_17700 h_loc_23629
  have h_loc_4398 : SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis := c.polynomial_condition_7 
  have h_loc_16881 : SiegelGeometry.holds_for_admissible_forms.differential_extension_condition_2 := c.differential_extension_condition_holds h_loc_4398
  have h_loc_15472 : SiegelGeometry.holds_for_admissible_forms.differential_subfield_condition := c.analytic_continuity_13 h_loc_17700
  have h_loc_14868 : SiegelGeometry.holds_for_admissible_forms.smooth_action_condition_2 := c.differential_norm_bound 
  have h_loc_18322 : SiegelGeometry.holds_for_admissible_forms.projective_image_homogenization_principle := c.mul_106 h_loc_14868
  have h_loc_23894 : SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis_6 := c.ring_differentiability 
  have h_loc_5902 : SiegelGeometry.holds_for_admissible_forms.complex_sequence_estimate := c.derivation_coordinate_eq_sum 
  have h_loc_24967 : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1 := c.deriv_eq_sub_base_value 
  have h_loc_20042 : SiegelGeometry.holds_for_admissible_forms.continuous_derivative_bound_3 := c.tensor_valuation_bound h_loc_5741 h_loc_5902 h_loc_24967
  have h_loc_9474 : SiegelGeometry.holds_for_admissible_forms.orthogonal_projection_differential_condition := c.coordinate_ratio_bound h_loc_5741 h_loc_5902 h_loc_20042
  have h_loc_13747 : SiegelGeometry.holds_for_admissible_forms.matrix_inv_and_det_derivative_formulas := c.mem_subfield_of_algebraic_sequence h_loc_5741
  have h_loc_21227 : SiegelGeometry.holds_for_admissible_forms.differentiability_condition_46 := c.norm_continuity_condition 
  have h_loc_18894 : SiegelGeometry.holds_for_admissible_forms.invariant_image_of_projection_trace_zero := c.translate_bound_of_nilpotent_ad 
  have h_loc_3263 : SiegelGeometry.holds_for_admissible_forms.coordinate_field := c.shifted_commutator_sandwich_eq_zero h_loc_5741 h_loc_13747 h_loc_18894
  have h_loc_1850 : SiegelGeometry.holds_for_admissible_forms.differential_continuity_condition_1 := c.matrix_norm_estimate_1 h_loc_5741 h_loc_20042 h_loc_3263
  have h_loc_2367 : SiegelGeometry.holds_for_admissible_forms.prime_level_subgroup_1 := c.ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_loc_23894
  have h_loc_25068 : SiegelGeometry.holds_for_admissible_forms.log_growth_on_upper_strip := c.analytic_family_condition_11 h_loc_17700 h_loc_12406 h_loc_2367
  have h_loc_22555 : SiegelGeometry.holds_for_admissible_forms.analytic_neighborhood_condition_1 := c.analytic_continuity_20 h_loc_16881 h_loc_18322 h_loc_25068
  have h_loc_15765 : SiegelGeometry.holds_for_admissible_forms.continuous_analytic_bound := c.analytic_extension_continuity 
  have h_loc_22089 : SiegelGeometry.holds_for_admissible_forms.analytic_extension_condition_37 := c.matrix_action_continuity h_loc_20042 h_loc_15472
  have h_loc_6568 : SiegelGeometry.holds_for_admissible_forms.intermediate_field_analyticity_2 := translation_analyticity_over_intermediate_field h_loc_20042 h_loc_21227 h_loc_1850 h_loc_22555 h_loc_15765 h_loc_22089
  have h_loc_20472 : SiegelGeometry.holds_for_admissible_forms.analytic_regularity_hypothesis := c.eventually_det_norm_controls_sum h_loc_5741 h_loc_5902 h_loc_24967 h_loc_20042 h_loc_9474
  have h_loc_23253 : SiegelGeometry.holds_for_admissible_forms.differential_independence_condition_5 := c.finite_differential_condition_8 
  have h_loc_21401 : SiegelGeometry.holds_for_admissible_forms.lie_commutator_closure_condition := c.analytic_extension_condition_73 
  have h_loc_3295 : SiegelGeometry.holds_for_admissible_forms.root_pairing_trichotomy_2 := c.a3 
  have h_loc_18148 : SiegelGeometry.holds_for_admissible_forms.intersection_finrank_constant := c.submodule_continuity 
  have h_loc_14402 : SiegelGeometry.holds_for_admissible_forms.differential_independence_3 := c.iterate_two_pow_le_ack 
  have h_loc_1704 : SiegelGeometry.holds_for_admissible_forms.siegel_analytic_condition := analytic_map_property h_loc_5902 h_loc_20042 h_loc_9474 h_loc_22089 h_loc_21401 h_loc_18148 h_loc_14402
  have h_loc_16382 : SiegelGeometry.holds_for_admissible_forms.block_diagonal_replication_exists := c.hsum 
  have h_loc_7043 : SiegelGeometry.holds_for_admissible_forms.EffectiveFiberHypotheses := continuous_norm_property h_loc_20472 h_loc_16382 h_loc_6568
  have h_loc_17286 : SiegelGeometry.holds_for_admissible_forms.prime_power_differential_independence_condition := c.differential_independence_2 
  have h_loc_4565 : SiegelGeometry.holds_for_admissible_forms.germ_subgroup_scalar_extension := c.analytic_family_continuity 
  have h_loc_11589 : SiegelGeometry.holds_for_admissible_forms.lattice_pair_integral_polynomial_condition := analytic_regularity_holds_1 h_loc_5902 h_loc_20042 h_loc_7043 h_loc_23253 h_loc_17286 h_loc_4565
  have h_loc_10727 : SiegelGeometry.holds_for_admissible_forms.is_compatible_lie_extension := c.n0 
  have h_loc_5619 : SiegelGeometry.holds_for_admissible_forms.analytic_comparison_property := c.finite_index_condition_51 
  have h_loc_4011 : SiegelGeometry.holds_for_admissible_forms.symplectic_action_continuity_condition := c.polynomial_compatibility_14 
  have h_loc_9935 : SiegelGeometry.holds_for_admissible_forms.analytic_local_inverse_criterion := c.analytic_finite_family 
  have h_loc_11410 : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup := c.c0 
  have h_loc_1542 : SiegelGeometry.holds_for_admissible_forms.weierstrass_arithmetic_condition_12 := c.analytic_continuity_condition_68 h_loc_11410 h_loc_9935
  have h_loc_24782 : SiegelGeometry.holds_for_admissible_forms.analytic_continuity_condition_7 := c.matrix_polynomial_condition_7 
  have h_loc_23186 : SiegelGeometry.holds_for_admissible_forms.local_section_analytic_continuity_condition := c.analytic_condition_2 h_loc_1542 h_loc_24782
  have h_loc_2205 : SiegelGeometry.holds_for_admissible_forms.exists_dvd_of_box_dimension := c.c1 h_loc_17700 h_loc_1542 h_loc_23186
  have h_loc_2850 : SiegelGeometry.holds_for_admissible_forms.constraint_indicator_product := m.f1 
  have h_loc_18612 : SiegelGeometry.holds_for_admissible_forms.joint_observable_filtration := m.f2 
  have h_loc_2720 : SiegelGeometry.holds_for_admissible_forms.binary_cubic_value_1 := m.map_ring_bifiltration_exp_mul_exp h_loc_4398 h_loc_23186
  have h_loc_7976 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition := m.analytic_norm_condition 
  have h_loc_10230 : SiegelGeometry.holds_for_admissible_forms.equivariant_analytic_independence_condition := m.analytic_independence_2 h_loc_7976
  have h_loc_4278 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_hypothesis := m.analytic_independence_condition_9 
  have h_loc_2646 : SiegelGeometry.holds_for_admissible_forms.analytic_vanishing_of_rat_points := m.finite_analytic_condition_3 
  have h_loc_12642 : SiegelGeometry.holds_for_admissible_forms.lifted_coordinate_equivariance_up_to_scalar := m.matrix_independence_2 G.ring_property_of_nondegenerate h_loc_24967 h_loc_17700 h_loc_10230 h_loc_2646
  have h_loc_7259 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_11 := analytic_independence_property h_loc_5741 h_loc_17700
  have h_loc_16463 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2 := m.analytic_independence_3 h_loc_10230
  have h_loc_7611 : SiegelGeometry.holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws := c.analytic_map_continuity_4 h_loc_17700
  have h_loc_19170 : SiegelGeometry.holds_for_admissible_forms.constantZero_1 := c.exi_122 
  have h_loc_3645 : SiegelGeometry.holds_for_admissible_forms.section_derivative_polynomial_condition := c.analytic_condition h_loc_5741 h_loc_13747
  have h_loc_18085 : SiegelGeometry.holds_for_admissible_forms.differential_field_condition_11 := c.blm_100 h_loc_5741 h_loc_13747 h_loc_19170 h_loc_3645
  have h_loc_2561 : SiegelGeometry.holds_for_admissible_forms.adjoint_mem_and_neg_eigenvalue := c.t1 h_loc_5741 h_loc_15472
  have h_loc_21353 : SiegelGeometry.holds_for_admissible_forms.exists_symplectic_action_with_shift := c.n1 
  have h_loc_15453 : SiegelGeometry.holds_for_admissible_forms.polynomial_relation_on_analytic_image := c.continuity_condition_1 h_loc_9935
  have h_loc_4590 : SiegelGeometry.holds_for_admissible_forms.analytic_coordinates_of_polynomial_relation := c.analytic_condition_3 h_loc_10727
  have h_loc_19226 : SiegelGeometry.holds_for_admissible_forms.exists_local_siegel_curve_relations := c.mixed_sum_le_cube h_loc_21353 h_loc_15453 h_loc_4590 h_loc_5619
  have h_loc_20663 : SiegelGeometry.holds_for_admissible_forms.local_period_chart_of_vacuum_relations := c.analytic_condition_6 h_loc_11410 h_loc_21353 h_loc_4011
  have h_loc_12437 : SiegelGeometry.holds_for_admissible_forms.analytic_section_of_local_period_chart := c.continuity_condition_11 h_loc_5741 h_loc_9935
  have h_loc_3982 : SiegelGeometry.holds_for_admissible_forms.dedekind_model_condition_3 := c.eight_mul_sq_le_add_three_cube h_loc_10727 h_loc_4011
  have h_loc_7046 : SiegelGeometry.holds_for_admissible_forms.analytic_growth_condition_3 := c.analytic_map_continuity_1 h_loc_10727 h_loc_21353 h_loc_15453 h_loc_4590 h_loc_3982
  have h_loc_24663 : SiegelGeometry.holds_for_admissible_forms.local_section_continuity_condition := c.continuity_condition_9 h_loc_5741 h_loc_13747 h_loc_10727 h_loc_15453 h_loc_4590 h_loc_3982
  have h_loc_5872 : SiegelGeometry.holds_for_admissible_forms.section_analytic_polynomial_condition := c.matrix_entry_continuity h_loc_5741 h_loc_10727 h_loc_21353
  have h_loc_24917 : SiegelGeometry.holds_for_admissible_forms.analytic_section_polynomial_condition := c.matrix_map_continuity h_loc_19170
  have h_loc_19209 : SiegelGeometry.holds_for_admissible_forms.vector_submodule_of_matrix := c.evr_100 h_loc_10727 h_loc_21353 h_loc_3645 h_loc_5872 h_loc_24917
  have h_loc_10088 : SiegelGeometry.holds_for_admissible_forms.restricted_power_series_error_bound := c.continuity_condition_5 h_loc_5741
  have h_loc_12900 : SiegelGeometry.holds_for_admissible_forms.analytic_polynomial_hypothesis_7 := c.finite_family_condition_32 
  have h_loc_21132 : SiegelGeometry.holds_for_admissible_forms.dedekind_weierstrass_of_integrality := analytic_extension_continuous G.f.siegel_differential_condition h_loc_18612
  ⟨h_loc_17700, h_loc_12406, h_loc_16881, h_loc_15472, h_loc_18322, h_loc_4398, h_loc_23894, h_loc_5902, h_loc_24967, h_loc_20042, h_loc_5741, h_loc_9474, h_loc_13747, h_loc_21227, h_loc_6568, h_loc_20472, h_loc_23253, h_loc_21401, h_loc_3295, 
    h_loc_1704, fl.scalar_field_condition, fl.group_field_condition, G.f.matrix_nondegenerate, fl.continuous_group_condition, G.f.siegel_group_condition, fl.analytic_matrix_condition_20, fl.analytic_matrix_condition_3, fl.analytic_continuity_19, h_loc_11589, G.f.period_coordinates_3, G.f.siegel_polynomial_continuity, 
    G.f.common_zeros_bound_1, h_loc_10727, G.f.lie_trace_nondegenerate_1, G.f.coefficient_norm_1, fb.hB1, fl.module_condition_1, fb.adm_100, fb.intermediate_field_matrix_2, G.f.binary_map_property_1, h_loc_5619, h_loc_4011, h_loc_9935, h_loc_2205, h_loc_2850, h_loc_18612, 
    h_loc_2720, fb.integral_polynomial_condition_33, h_loc_10230, h_loc_4278, h_loc_12642, h_loc_7259, G.f.siegel_differential_condition, fb.analytic_number_field_condition, h_loc_16463, h_loc_7611, h_loc_18085, h_loc_2561, h_loc_21353, h_loc_19226, h_loc_20663, h_loc_12437, 
    h_loc_7046, h_loc_24663, h_loc_19209, h_loc_10088, h_loc_12900, fl.analytic_continuity_2, h_loc_21132, h_loc_3645, h_loc_11410, h_loc_3982, fl.finite_analytic_condition_6, coordinate_bound_of_growth.polynomial_compatibility_11⟩

theorem coordinate_polynomial_and_height_bounds (r : ObservableFiltrationHypotheses) (c : SiegelGeometry.holds_for_admissible_forms.Core) (m : SiegelGeometry.holds_for_admissible_forms.ProjectiveImageCriterion) (G : ValuationGrowthHypotheses) (fl : ComplexMatrixIdentities) (coordinate_bound_of_growth : AdmissibleMatrixHypotheses) (fb : ComplexMatrixHypotheses) :
    differential_coordinate_value ∧ theta_level_analytic_continuity_condition ∧ complex_analytic_condition ∧ height_bound_condition_3 :=
  have h := filtration_analytic_bounds r (extension_of_matrix_hypotheses c m G fl coordinate_bound_of_growth fb)
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

end is_admissible_matrix.holds_for_admissible_forms
