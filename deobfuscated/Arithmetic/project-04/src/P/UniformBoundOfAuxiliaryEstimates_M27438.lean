import P.ComapTrivialOrDiscrete_M71183
import P.DistLeOfRareResidueError_M95360
set_option autoImplicit false
namespace UniformBounds_1.FieldReduction

theorem uniform_bound_of_auxiliary_estimates (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (eta : UniformBounds_1.differential_measure_bound_by_function) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (fin : UniformBounds_1.complex_family_condition) : UniformBounds_1.intermediate_field_ideal_condition_3 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine prime_specialization_of_uniformizer ?_ fin exists_ring_model_of_product_independence ge fr f f' exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio eta derivation_of_leibniz_1
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => RestrictedValuations.transcendence_under_algebraic_extension r.1 r.2 t, fun _ _ d d' => RestrictedValuations.power_series_map_of_derivations j t d.dual d'.dual⟩
end UniformBounds_1.FieldReduction
