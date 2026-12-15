import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsFixedTripotentOfIdempotent_M58355

set_option autoImplicit false
namespace ProjectiveVarieties_1.K
theorem field_bound_of_uniform_hypersurfaces : UniformHypersurfaceHypotheses → valuation_norm_bound_2 := fun o Ω _ _ _ _ _ _ _ _ _ _ _ _ _ y μ _ tb exists_valuation_comparison_family _ permuted_coordinate_valuation_gap definable_vector_combination =>
  ⟨IntermediateFieldValuation_4.exists_fixed_tripotent_of_idempotent Ω y μ, IntermediateFieldValuation_4.exists_bounded_rational_witness o.valuation_estimate_of_uniform_bounds o.exists_homogeneous_of_bounded_polynomial o.dvd_of_locally_bounded_ratio o.dvd_of_frequently_pow_dvd o.finite_bound_of_analytic_condition o.intermediate_valuation_condition_holds_4 tb exists_valuation_comparison_family permuted_coordinate_valuation_gap.2.1 definable_vector_combination, IntermediateFieldValuation_4.valuation_realization_apply permuted_coordinate_valuation_gap.2.1, fun _ _ _ _ _ _ h => if_pos h⟩
end ProjectiveVarieties_1.K
