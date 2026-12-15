import P.HeightEstimateOfPullback_M36659
import P.HeightBoundOfAnalyticAction_M05257
import P.BlockMatrixCommutatorEq_M33200
import P.FinrankAddInfLe_M82883
import P.AnalyticMatrixOfIntermediateField_M62071

set_option autoImplicit false
namespace ArithmeticMatrix.C
open finite_scale_index

theorem height_estimate_of_analytic_fibers (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (analytic_polynomial_of_lie_height_1 : analytic_polynomial_condition_11) (exists_ring_maps_with_nilpotent_images : filtration_integrability_condition_1) (exists_generators_with_coordinate_ratios : segment_estimate_of_transverse_separation)
    (period_lattice_transform : arithmetic_height_compatibility) (wei_121 : infinite_place_bound_condition_2) (emb : tagged_matrix_analytic_condition) (dom : local_conjugate_weight_compatibility) (aut : zilber_pink_height_bound_13) (closed_or_finite_span_obstruction : analytic_matrix_condition_4) (grp : even_theta_relations_condition_5) (analytic_estimate_of_local_identity : infinite_place_condition) (homogeneous_pullback_vanishing : archimedean_polynomial_condition) (mod : arithmetic_degree_compatibility) (alg : arithmetic_polynomial_degree_condition_2)
    (S : DerivationEmbeddingInvariance) (sp : even_theta_relations_hold S) (smul_mixed_monomial_inl : even_theta_generation S) (zp : matrix_differential_hypothesis_1) : pullback_matrix_submodule_condition ∧ intermediate_polynomial_condition_3 ∧ matrix_submodule_condition_10 :=
  height_estimate_of_pullback a x y height_bound_of_valuation_bounds l1 wei_121 emb dom aut closed_or_finite_span_obstruction grp analytic_estimate_of_local_identity homogeneous_pullback_vanishing mod alg (card_common_zeros_le_of_not_dvd.projective_matrix_submodule_criterion a)
    (Sc.height_bound_of_analytic_action a x (exponential_coordinate_list.analytic_action_of_algebraic_data a) polynomial_bound_of_canonical_heights height_bound_of_valuation_bounds analytic_polynomial_of_lie_height_1 period_lattice_transform alg aut grp (PolynomialSubstitution_15.den a x aut) (PolynomialSubstitution_15.valuation_condition_of_heights a x aut) (PolynomialSubstitution_15.imaginary_coordinates_transform a aut) closed_or_finite_span_obstruction emb) S
    (T.matrix_condition_of_analytic_fiber a x y exists_square_decomposition_of_quartic height_bound_of_valuation_bounds l1 exi_119 exists_ring_maps_with_nilpotent_images exists_generators_with_coordinate_ratios mod period_lattice_transform alg wei_121 S sp smul_mixed_monomial_inl) zp

end ArithmeticMatrix.C
