import P.CoefficientBoundOfAlgebraicIndependenc_M22060

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

theorem block_evaluation_bound (i : standard_monomial_index_condition) (w : submodule_group_condition) (f : field_degree_condition_of_degree_two) (s : submodule_group_condition_2) (sp : subobject_modular_independence_condition) (p : galois_plane_data_of_integral_zero_bounds) (e : prime_polynomial_reduction_2) :
    radial_contraction_quadratic_inequality :=
  e i (f (w i)) (s i (f (w i))) (p i (sp i))

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters
