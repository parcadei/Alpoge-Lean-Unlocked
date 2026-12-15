import P.GrowthDualityHypothesesOfSizeBounds_M46514
import P.NumberFieldMatrixComparison_M01018
import P.PolynomialPropertyConstantFour_M72321

namespace w_arith.NatBounds.FiniteEnumeration_12

open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.PolynomialRelations_11 w_arith.AbelianHeights_1.RankOneRootRelations w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

def stage_size (t : ℕ) : ℕ := 2 * degree_bound_sequence (height_slope_bound matrix_differential_bound) t

theorem polynomial_genus_estimate : polynomial_growth_bounds stage_size genus_bound_4 := by
  intro g hg
  obtain ⟨h₀, h⟩ := (computable_root_relation_set BasicResults.radial_contraction_of_theta_locus Pol_100.integral_size_bound_1).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : growth_envelope g M ≤ stage_size (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, jacobian_bound_mono le hs, hS⟩

def binary_growth_function : ℕ → ℕ → ℕ := generator_index genus_bound_4

def recursive_parameter_bound : ℕ → ℕ → ℕ → ℕ → ℕ := composite_growth_bound_1 stage_size projective_image_extension_degree_bound (jump_1 (jump_1 projective_image_extension_degree_bound))

theorem explicit_number_field_matrix_bound : uniform_polynomial_bounds_1 binary_growth_function recursive_parameter_bound :=
  have l := (BasicResults.growth_duality_hypotheses_of_size_bounds.2.2.2.2 _ fun _ => le_rfl).2.1
  number_field_matrix_comparison l.2.2.2.2.1 l.2.2.1 (BasicResults.stable_lift_of_double_jump BasicResults.growth_duality_hypotheses_of_size_bounds.2.1 _ fun _ => le_rfl) polynomial_genus_estimate

theorem natural_bound_computable_1 : computable_uniform_polynomial_bounds :=
  computability_of_polynomial_transform (polynomial_transform_of_integrality BasicResults.radial_contraction_of_theta_locus Pol_100.integral_size_bound_1)

end w_arith.NatBounds.FiniteEnumeration_12
