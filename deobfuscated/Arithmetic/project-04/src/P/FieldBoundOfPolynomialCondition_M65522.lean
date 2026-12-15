import P.WeightedIrreducibilityBounds_M55354
import P.EtaleSolutionProductRatio_M72690

set_option autoImplicit false
namespace UniformPoints_1.ValuationBasis
open UniformBounds_1 ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set

theorem field_bound_of_polynomial_condition (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) : UniformPoints_1.valuation_extension_neighborhood_principle := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨exi_122, combine_algebra_blocks, u, i, d, hu⟩ lie_generators_eq_smul un g_of_lefschetz_and_symmetric_operators le
  obtain ⟨o, -, -, up, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O u i d
  obtain ⟨wei_121, is_term_eval_section, -⟩ := uniform_points_of_dehomogenization_1 k K fg σ z D f O _ o.2 lie_generators_eq_smul
  obtain ⟨g1, g2⟩ := matrix_specialization_of_nonzero_coord exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio aev_100 finite_bound_of_analytic_condition f exi_122 (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu wei_121 g_of_lefschetz_and_symmetric_operators
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 exi_122
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (combine_algebra_blocks j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ wei_121)
  have valuation_nat_cast_eq_one_of_ne_zero : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : siegel_uniformization_1 O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, valuation_specialization_of_integral_generator⟩ := exists_map_of_projective_relations exists_homogeneous_of_bounded_polynomial aev_100 f (up π un) p
    have bounded_complexity_of_uniform_implication := drop o.2 (valuation_specialization_of_integral_generator i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ valuation_nat_cast_eq_one_of_ne_zero, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (eval_complexity_bound D (Function.update u i π)) := by
      simpa using ((finite_bound_of_analytic_condition k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, lie_generators_eq_smul.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), valuation_of_transcendence_basis f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (eval_complexity_bound D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl bounded_complexity_of_uniform_implication)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ valuation_nat_cast_eq_one_of_ne_zero] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end UniformPoints_1.ValuationBasis
