import P.ArithmeticCompatibility_M34877
import P.UniformMatrixEstimateOfArithmetic_M83979
import P.SumEqSingleOfEqNeutral_M32620

set_option autoImplicit false
namespace ArithmeticAlgebra.has_prescribed_valuation_weights_1
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation

theorem etale_solution_transfer (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) : separating_level_coordinates_of_base := fun g => is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g)
    (is_admissible_matrix.ThresholdIndexedPath.eve_100 (period_lattice_transform g) (uniform_matrix_estimate_of_arithmetic a d period_lattice_transform al g))) fun M M0 ⟨⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, period_lattice_transform, a0⟩ lie_word_functional_list r B κ _ θ 𝒯 b => by
  have combine_algebra_blocks := a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨h_arg_14064, dyadic_quadratic_valuation_bound⟩, -⟩ := a.b.finite_index_condition_24 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨𝒟, -⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting a.l.module_condition_1 combine_algebra_blocks dyadic_quadratic_valuation_bound
  obtain ⟨h_arg_1630, local_congruence_of_intertwining⟩ := (period_lattice_transform r ⊥ 𝒟 lie_word_functional_list B κ θ 𝒯 b).1
  refine ⟨⟨M0, lie_word_functional_list, ⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, 𝒯, b⟩, ⟨h_arg_1630, local_congruence_of_intertwining⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 lie_word_functional_list B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne z m')
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := mul_ne_zero_iff.1 n
    obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := combine_algebra_blocks.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 eight_mul_sq_le_add_three_cube) power_growth_estimate_of_le_pow, funext fun i =>
      (eq_div_of_mul_eq power_growth_estimate_of_le_pow (congrFun e (i, k.2))).trans (by simp only [exists_generators_with_coordinate_ratios, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 polynomial_bound_by_sixth_power) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [exists_generators_with_coordinate_ratios, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((combine_algebra_blocks.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end ArithmeticAlgebra.has_prescribed_valuation_weights_1
