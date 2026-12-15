import P.MatrixBoundOfEmbeddingWeights_M29094
import P.TrdegOfIndependentCoordinatePolynomial_M64878
import P.ArithmeticImageAnalyticLocus_M08037

set_option autoImplicit false
namespace ArithmeticMatrix.C
open finite_scale_index

theorem height_estimate_of_pullback (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (wei_121 : infinite_place_bound_condition_2) (emb : tagged_matrix_analytic_condition) (dom : local_conjugate_weight_compatibility) (aut : zilber_pink_height_bound_13) (closed_or_finite_span_obstruction : analytic_matrix_condition_4) (grp : even_theta_relations_condition_5)
    (analytic_estimate_of_local_identity : infinite_place_condition) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (mod : arithmetic_degree_compatibility) (alg : arithmetic_polynomial_degree_condition_2) (total_degree_aeval_le_sq : lie_factor_locus_realization) (transfer_local_bound_1 : matrix_hypothesis_1) (S : DerivationEmbeddingInvariance) (exists_scalar_transform_of_homogeneous : even_theta_matrix_condition S) (zp : matrix_differential_hypothesis_1) :
    pullback_matrix_submodule_condition ∧ intermediate_polynomial_condition_3 ∧ matrix_submodule_condition_10 :=
  have t := RationalBoxApproximation.matrix_bound_of_embedding_weights a x.lv y.pd height_bound_of_valuation_bounds l1 wei_121 emb dom aut closed_or_finite_span_obstruction grp analytic_estimate_of_local_identity homogeneous_pullback_vanishing (Adj_100.matrix_bound_of_analytic_polynomial a x y height_bound_of_valuation_bounds) total_degree_aeval_le_sq transfer_local_bound_1 vanishing_of_many_curve_points_2.matrix_structure_condition mod alg ⟨S, exists_scalar_transform_of_homogeneous⟩
  ⟨t, vanishing_of_many_curve_points_2.homogeneous_triple_comparison.1 zp, vanishing_of_many_curve_points_2.homogeneous_triple_comparison.2 vanishing_of_many_curve_points_2.matrix_structure_condition t⟩

end ArithmeticMatrix.C
