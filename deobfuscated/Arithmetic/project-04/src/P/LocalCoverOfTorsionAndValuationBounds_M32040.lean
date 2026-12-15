import P.ContainsSpecialLinear_M33025
import P.DerivationDivPow_M99919
set_option autoImplicit false

namespace UniformPoints_1.PrimeExtension.P

theorem local_cover_of_torsion_and_valuation_bounds (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.P.local_cover_coefficient_compatibility := by
  intro k K _ _ _ _ _ σ _ _ z D f μ O h D' m g e o f' hh e0
  exact siegel_uniformization_specialization exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd aev_100 finite_bound_of_analytic_condition f (UniformPoints_1.P.sum_109 O) (fun _ _ _ u q => sup_uniformizer_exponents_eq_order u q) (ceil_div_le_self m (μ O)) g o f' hh e0
end UniformPoints_1.PrimeExtension.P
