import P.WeightedIrreducibilityBounds_M55354
import P.ValuationPowDegreeLeOfTotalDegreeLe_M03995

set_option autoImplicit false
namespace UniformPoints_1.EffectiveEncoding
theorem uniform_points_of_dehomogenization_1 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.intermediate_field_descent_condition_4 := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family O y exists_invariant_of_bounded_degree ⟨yo, D', f, valuation_specialization_of_integral_generator⟩
  obtain ⟨n, ch⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ y f.tb).2 z D exists_valuation_comparison_family
  exact ⟨n, etale_solution_iff yo valuation_specialization_of_integral_generator (ch D' f), fun π un p p0 => valuation_pow_degree_le_of_total_degree_le exists_invariant_of_bounded_degree f.dual valuation_specialization_of_integral_generator un _ p p0 le_rfl⟩
end UniformPoints_1.EffectiveEncoding
