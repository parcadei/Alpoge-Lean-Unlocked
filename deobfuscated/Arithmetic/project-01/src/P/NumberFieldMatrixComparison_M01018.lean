import P.ComputableFieldExtensionBound_M61879
import P.ZeroFamilyAdmissible_M37779
import P.SignedLevelBound_M22255
import P.SummableNormThetaTerms_M03612

namespace w_arith.NatBounds.FiniteEnumeration_12

open w_arith.AbelianHeights_1 NumberFieldEmbeddings_1

def generator_index (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := auxiliary_size_bound_2 (fun g n => 4 * signed_level_realization g (n + 1)) (fun _ => 4) M₀

def composite_growth_bound_1 (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  composite_degree_bound_1 (fun g n M d => level_bound_2 g M (n + 1) * d)
    (generation_degree_bound S pairing_bound (recursive_majorant_1 E.constantZero_1 G G₁ G))

theorem number_field_matrix_comparison {M₀ S G G₁ : ℕ → ℕ} (hS : number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G) (hG : number_field_absolute_value_condition_33.polynomial_elimination_principle G)
    (hC : scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁) (h : polynomial_growth_bounds S M₀) : uniform_polynomial_bounds_1 (generator_index M₀) (composite_growth_bound_1 S G G₁) :=
  effective_arithmetic_of_polynomial_bounds zero_family_admissible hS hG hC h signed_level_bound polynomial_property_constant_four finite_complex_matrix_condition

attribute [local irreducible] Computable level_bound_2 signed_level_realization in
theorem computability_of_polynomial_transform (h : exists_computable_polynomial_bound_parameters) : computable_uniform_polynomial_bounds :=
  have hB : Computable E.constantZero_1 := E.MultiplicativeMajorantFamily.computability_result.2 _ _ E.ConstantFamily_1.component_count_le E.MultiplicativeMajorantFamily.computability_result.1
  computable_arithmetic_of_effective_bounds E.constantZero_1 hB zero_family_admissible h (M₁ := fun g n => 4 * signed_level_realization g (n + 1))
    (C₁ := fun g n M d => level_bound_2 g M (n + 1) * d) (M₂ := fun _ => 4) computable_four_mul_signed_level
    computable_scaled_successor_bound (.const 4) signed_level_bound polynomial_property_constant_four finite_complex_matrix_condition

end w_arith.NatBounds.FiniteEnumeration_12
