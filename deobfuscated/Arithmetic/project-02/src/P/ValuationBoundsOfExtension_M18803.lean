import P.IdealMultiplicityLe_M33843
import P.ScaledBallMeanLeIntegral_M14573
import P.ExistsFullRootPresentation_M42324
import P.PolynomialBoundOfRadialContraction_M07521
import P.ExistsUniformTraceBound_M75881
import P.ContDiffClmApplyOfContDiff_M25759
import P.IdealBoundOfEquivariantInterpolation_M28997
import P.NumberFieldCoordinateConditions_M94029

namespace w_arith.ValuedFieldExtensions_5

open valued_extension_condition SmoothCenterResolutionWithNormalizedGap

theorem polynomial_subspace_absolute_value_bound : wit_100.witt_minpoly_parameter_inequality := wit_100.number_field_bound_of_normal_level exists_map_of_projective_relations (IntermediateFieldIndependence_2.Variants_1.done IntermediateFieldIndependence_2.auxiliary_polynomial_bounds_pow).2.2.1

theorem polynomial_subspace_finite_set_bound : wit_100.approximation_condition :=
  have v := pointwise_stabilizer_1.exists_bihomogeneous_coordinates exists_map_of_projective_relations
  have t := Loc.growth_duality_hypotheses_of_size_bounds exists_map_of_projective_relations (discriminant_error_bound.done exists_map_of_projective_relations) v
  wit_100.exists_full_root_presentation exists_map_of_projective_relations (IntermediateFieldIndependence_2.Variants_1.done IntermediateFieldIndependence_2.auxiliary_polynomial_bounds_pow).2.2.1 v absolute_value_extension_laws ring_expr_equivariant_radial_contraction equivariant_radial_contraction_holds (Loc.done t).2.1
    polynomial_subspace_absolute_value_bound (wit_100.linear_independence_of_constants_field exists_map_of_projective_relations.has_100) (wit_100.index t)

theorem valuation_bounds_of_extension (k : Scheme.Ari_101) (w : SmoothCurve_1.curve_base_change_condition) (p : ∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g)
    (s : EquivariantVectorCovectorFamily.intermediate_field_valuation_extension_condition_3) : valuation_coefficient_bound ∧ matrix_family_valuation_condition :=
  have g := valuation_growth_of_auxiliary_bounds k w
  wit_100.valuation_bounds_of_substitution g.place (ConePolynomialSystem.intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1)
    (ConePolynomialSystem.scheme_property_of_subfield g.scheme_absolute_value_data g.place) (affine_local_scheme_criterion k w) p polynomial_subspace_finite_set_bound (wit_100.constant_weight_log_bound g) (wit_100.ideal_bound_of_equivariant_interpolation k g.has_100 s)
    (wit_100.polynomial_bound_of_radial_contraction g equivariant_radial_contraction_holds)

end w_arith.ValuedFieldExtensions_5
