import P.CoefficientBoundOfAlgebraicIndependenc_M87277

namespace w_arith.IntermediateFieldIndependence_2.Height

open uniform_ideal_estimate

theorem block_evaluation_bound (t1 : integral_matrix_condition_31) (t2 : integral_dependence_condition_2) (matrix_submodule_bound_combined : integral_closure_condition_1) (integral_base_of_positive_level : integral_matrix_comparison) (h1 : valued_submodule_condition_5) (h2 : valued_submodule_condition_1)
    (h3 : valued_submodule_bound) (h4 : analytic_regularity_condition_2) (h5 : valuation_span_condition_1) (abv_100 : valued_submodule_condition_6) (h7 : valued_span_condition) (h_loc_9582 : relative_abc_fixed_degree_reduction)
    (h_loc_102 : valuation_lattice_condition) (hlo_156 : complex_period_predicate) (h_loc_5274 : valued_submodule_condition_3) (h12 : arithmetic_growth_of_local_bounds) (h13 : bounded_embedding_set_of_rank_conditions) (h_le_3817 : valued_submodule_condition_8)
    (h_lt_190 : valuation_space_condition) (h_lt_382 : skolem_bound_condition) (c : Bou_101) (a : ValuationNormMeanHypotheses) (m : GaussSumFactorizationData) (f : DifferentialExactness)
    (b : differential_exactness_valuation_condition) (s : exists_integral_projective_local_section) (u : differential_exactness_valuation_condition_1) : Positivity_1 :=
  have co := t1 c
  have ex := abv_100 c a s b co (h1 c m f co (t2 c) (matrix_submodule_bound_combined c co (t2 c))) (h3 c m f co (integral_base_of_positive_level c a m f) (h2 c m)) (h4 a)
  have fl := hlo_156 c a b (h5 a) ex (h_loc_9582 c a b co (h4 a))
  have matrix_coordinate_polynomial_of_nondegenerate := h_loc_5274 c a b (h5 a)
  have up := h12 u fl matrix_coordinate_polynomial_of_nondegenerate
  have sg := h_le_3817 (h_loc_102 c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  h_lt_382 a u up sg (h_lt_190 a b (h5 a) fl matrix_coordinate_polynomial_of_nondegenerate (h13 c a b u) sg)

end w_arith.IntermediateFieldIndependence_2.Height
