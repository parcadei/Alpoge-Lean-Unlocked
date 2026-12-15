import P.PolynomialAtlasHypotheses_M21856
import P.PolynomialExpressionBoundMapOfMonomial_M69190
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition is_admissible_matrix.galois_equivariant_correspondence_growth
variable {g M : ℕ}

theorem filtered_prime_power_of_ratios : @tendsto_padic_of_pow_dvd_sub g = exists_uniform_fixed_space_bounds := by
  funext M τ c z
  rw [tendsto_padic_of_pow_dvd_sub, witt_series_eval, exists_uniform_fixed_space_bounds, combined_coordinate_index, automorphic_factor_exp]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_family_apply, relation_idempotent_presentation, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem complex_matrix_index_condition : dedekind_domain_condition_22 := fun g M h4 h a b c d e => by
  rw [filtered_prime_power_of_ratios]
  exact uniform_bounds_of_local_estimates (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, relation_idempotent_presentation]; omega

theorem dedekind_ideal_property_holds : galois_equivariant_correspondence_growth.dedekind_ideal_property := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := exists_theta_relation_polynomials h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := exists_alg_closed_constants_and_chain_rule h4 h Z c₀ c₁
  unfold deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum
  rw [filtered_prime_power_of_ratios]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem absolute_value_matrix_bound_3 : bounded_change_of_theta_derivative_coordinates := fun g M h4 h => (exists_uniform_evaluation_bound h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold deriv_div_sub_of_eigenvectors
  rw [filtered_prime_power_of_ratios]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end is_admissible_matrix.CompatibleRealComplexCoordinates
