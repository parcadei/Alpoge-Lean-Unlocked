import P.ScaledAdjointPair_M33133
import P.ExistsColumnChoiceForDetProduct_M70366
set_option autoImplicit false

theorem UniformPoints_1.DedekindIdeal.P.mul (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (eta_100 : UniformBounds_1.polynomial_relation_condition_18) : UniformPoints_1.P.field_polynomial_compatibility_1 := by
  intro k K N _ _ _ _ _ _ _ _ exists_independent_descent σ _ _ z D f
  exact UniformPoints_1.DedekindIdeal.P.prime_specialization_of_uniformizer exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition eta_100 f
