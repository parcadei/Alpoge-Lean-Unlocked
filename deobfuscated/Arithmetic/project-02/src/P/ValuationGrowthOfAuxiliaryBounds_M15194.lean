import P.Core_M06212
import P.Core_M61844
import P.Core_M62950
import P.ArchimedeanFormsOfLaurentOrder_M70184
import P.Core_M22239
import P.ArithmeticAndPolynomialImplications_M88481
import P.ExistsBihomogeneousCoordinates_M35253
import P.Core_M11301
import P.TransferInvariantValuationPredicate_M59726
import P.Int_M47395
import P.Core_M05410
import P.Core_M87030
import P.SpectralHypothesesOfExtensionLaws_M49176
import P.ExistsQuarticDuplicationMatrix_M33396
import P.FieldGroupProperty_M63301
import P.AbsoluteValueExtensionLaws_M20118
import P.CommutingNilpotentDerivationReduction_M03163
import P.Core_M37057
import P.ExistsBihomogeneousCoordinates_M36879
import P.ExistsBihomogeneousCoordinates_M79737
import P.ExistsBihomogeneousCoordinates_M31335

namespace w_arith.ValuedFieldExtensions_5

open valued_extension_condition SmoothCenterResolutionWithNormalizedGap

theorem pointwise_stabilizer_1 : GeometricReductionHypotheses :=
  ⟨FiniteScaleParameters.field_group_property, discriminant_error_bound.done, Inter.done, SaturatedSiegelFamilyData.done, ValuedSubspaces.done, Val.exists_bihomogeneous_coordinates, Loc.done⟩

theorem place_extension_principles : PlaceExtensionPrinciples :=
  ⟨absolute_value_extension_laws, spectral_hypotheses_of_extension_laws, fun c p v m => archimedean_forms_of_laurent_order c p v v.exists_lift_of_jacobian_ne_zero m.pole, exists_quartic_duplication_matrix, RingExpr.exists_bihomogeneous_coordinates, IntegralZeroSetBounds.exists_bihomogeneous_coordinates, Data_1.done, arithmetic_and_polynomial_implications⟩

theorem valuation_submodule_group_conditions : effective_form_valuation_extension_condition ∧ valuation_lifting_condition ∧ valuation_restriction_condition_13 :=
  ⟨Inter.done exists_map_of_projective_relations (discriminant_error_bound.done exists_map_of_projective_relations), SaturatedSiegelFamilyData.done exists_map_of_projective_relations FiniteScaleParameters.field_group_property⟩

theorem point_subgroup_of_valuation_conditions (s : respects_degree_bound.padic_complex_valuation_condition) : PointSubgroupData := pointwise_stabilizer_1.valuation_condition_of_geometric_reduction exists_map_of_projective_relations s

theorem field_and_matrix_bounds_of_ideal_bound (s : respects_degree_bound.padic_complex_valuation_condition) (d : ideal_bound_condition_2) : dedekind_weight_condition_2 ∧ polynomial_height_condition_9 :=
  value_direct_sum_ge_log_card pointwise_stabilizer_1 place_extension_principles exists_map_of_projective_relations (IntermediateFieldIndependence_2.Variants_1.done IntermediateFieldIndependence_2.auxiliary_polynomial_bounds_pow).2.2.1
    (ValuativeSubspaces.dedekind_arithmetic_condition.done exists_map_of_projective_relations.valuation_group_data exists_map_of_projective_relations.has_100 exists_map_of_projective_relations.transcendental_place_valuation) s d

theorem valuation_growth_of_auxiliary_bounds (k : Scheme.Ari_101) (w : SmoothCurve_1.curve_base_change_condition) : ConePolynomialSystem.ValuationGrowthHypotheses :=
  have v := pointwise_stabilizer_1.exists_bihomogeneous_coordinates exists_map_of_projective_relations
  have c := place_extension_principles.extend_absolute_value exists_map_of_projective_relations.has_100 absolute_value_extension_laws v (spectral_hypotheses_of_extension_laws absolute_value_extension_laws)
  have p := Scheme.commuting_nilpotent_derivation_reduction k exists_map_of_projective_relations.has_100
  ⟨exists_map_of_projective_relations.has_100, v, Val.absolute_value_valuation_compatibility_holds_1 Val.absolute_value_valuation_criterion_4, absolute_value_extension_laws, c, arithmetic_height_of_global_bound exists_map_of_projective_relations.has_100 c.eq, absolute_value_of_subextension_1 exists_map_of_projective_relations.has_100 absolute_value_extension_laws, k, w,
    p.place_condition_1, p.field_algebra_condition_17, p.exists_galois_extension_of_solution, p.number_field_abs_value_condition_3, p.submodule_independence_1, p.finite_submodule_data, p.number_field_extension_condition_157, p.scheme_polynomial_condition, p.tower_1, p.exists_curve_derivation_bound,
    p.finite_valuation_condition_41, p.scheme_valuation_property_1⟩

theorem affine_local_scheme_criterion (k : Scheme.Ari_101) (w : SmoothCurve_1.curve_base_change_condition) : number_field_ideal_condition_16 := (ConePolynomialSystem.done (valuation_growth_of_auxiliary_bounds k w)).1

theorem arithmetic_growth_of_auxiliary_bounds (k : Scheme.Ari_101) (w : SmoothCurve_1.curve_base_change_condition) (p : ∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g)
    (s : respects_degree_bound.padic_complex_valuation_condition) (d : ideal_bound_condition_2) : vojta_point_inequality ∧ curve_bound_with_log_norms :=
  ⟨Scheme.done k exists_map_of_projective_relations.has_100 p (field_and_matrix_bounds_of_ideal_bound s d).1, (ConePolynomialSystem.done (valuation_growth_of_auxiliary_bounds k w)).2 p (field_and_matrix_bounds_of_ideal_bound s d).2⟩

end w_arith.ValuedFieldExtensions_5
