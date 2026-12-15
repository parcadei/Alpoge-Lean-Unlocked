import P.ComplexMatrixReductionConsequences_M70010
import P.HeightMatrixBoundOfLocalEstimates_M84464
import P.SelectPlayerValue_M86845
import P.HeightBoundOfCmCount_M22693
import P.ExistsValuationAdaptedCoordinates_M85424
import P.DifferentialMembershipIff_M04459
import P.MatrixEstimateOfInjectiveRowSelection_M01561
import P.ComapTrivialOrDiscrete_M29306
import P.FinitePolynomialSystemEstimate_M23736
import P.StableUnderBaseChangedEndomorphism_M25818
set_option autoImplicit false

namespace CanonicalHeights_1.Poly
open w_arith.NatBounds.NaturalBounds

theorem norm_kronecker_eq_mul : P.ExtendedHeight.ThresholdIndexedPath := ⟨(hom_congruence_of_trace_nondegenerate · 0), _, _, uniform_threshold_bounds_log_square, fun g => ⟨trace_constant_pos g 0,
  (((by decide : Even 8).mul_right _).mul_right _), Dvd.intro_left _ rfl,
  (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (matrix_bound_add_level_bound_succ_le_ack g 0 0)⟩⟩

theorem reduction_lifts_iff_dvd_sub : PolynomialMatrixComplexityBounds where
  dual_matrix_algebra := w_arith.AbelianHeights_1.Dual.matrix_algebra_identity
  dual_intermediate_polynomials := dual_integral_subgroup_condition
  dual_integrality := dual_additive_lattice_condition
  dual_matrix_condition := w_arith.NatBounds.NaturalBounds.log_height_embedding_le
  dual_matrix_valuation := dual_polynomial_continuity_condition
  dual_dedekind_data := dual_has_class_group_bound
  dual_finite_continuity := dual_valued_subspace_axioms
  dual_polynomial_condition := exists_uniform_affine_relation_bound
  dual_intermediate_field_1 := w_arith.AbelianHeights_1.Dual.abelian_embedding_holds
  dual_matrix_family := w_arith.AbelianHeights_1.Dual.vector_covector_operator
  dual_dedekind_arithmetic := dual_extends_number_field_embedding
  dual_polynomial_differential := dual_ideal_norm_bound
  dual_geometric_continuity := w_arith.AbelianHeights_1.Dual.matrix_height_condition_holds
  neron_scheme_data := w_arith.AbelianHeights_1.Neron_1.prime_ideal_theorem
  neron_real_condition := dedekind_field_condition_holds_5
  intermediate_field_condition_111 := w_arith.NatBounds.RingArithmetic.lang_silverman_bound
  torsion_matrix_condition_1 := TorsionPoints_1.modular_matrix_condition_holds_4
  torsion_absolute_value := TorsionPoints_1.absolute_value_extension_condition_holds
  torsion_matrix_condition_3 := TorsionPoints_1.residue_matrix_condition_holds_1
  torsion_index_condition := TorsionPoints_1.finite_index_condition_holds_3
  finite_fiber_closure_1 := TorsionPoints_1.finite_fiber_closure_holds
  torsion_matrix_condition_6 := TorsionPoints_1.modular_matrix_condition_holds_3
  backward_orbit_weight := norm_kronecker_eq_mul
  number_field_matrix_condition_50 := CanonicalHeights_1.P.height_matrix_bound_of_local_estimates AlgebraicCoordinates.mat_110 weighted_transform_holds matrix_complexity_analytic_polynomial_condition number_field_place_valid finite_core_condition absolute_height_condition_holds

theorem canonical_height_lang_silverman_condition : base_change_lang_silverman_height_condition := valuation_bound_of_relation (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution)
theorem polynomial_lang_silverman_conjecture : lang_silverman_conjecture_1 := number_field_specialization_condition_holds (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution)
theorem field_tower_derivation_property_of_uniformity : BoundedSpecialization := bounded_specialization_1 (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution)
theorem point_family_regulator : uniform_lang_silverman := derivation_preserves_tate_valuation_ring (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution)
theorem differential_membership_iff : CMFieldProperties_1 := ⟨fun K _ A m c P => ⟨(exists_sign_labeling (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution) K A m c).1 P,
  (exists_sign_labeling (complex_matrix_reduction_consequences reduction_lifts_iff_dvd_sub TorsionPoints_1.exists_galois_extension_of_solution) K A m c).2.2 P⟩, P.select_player_value w_arith.AbelianHeights_1.arithmetic_condition_holds height_bound_conjecture_holds⟩
theorem finite_normalized_quadruples_of_height_le : dedekind_field_condition :=
  P.height_bound_of_cm_count AbelianSetting_1.differential_membership_iff ⟨_, ((AbelianSetting_1.integer_ring_of_bounds.2 _ _).1 FiniteMatrixOperators.polynomial_bound_of_size).2.2.1⟩

end CanonicalHeights_1.Poly
