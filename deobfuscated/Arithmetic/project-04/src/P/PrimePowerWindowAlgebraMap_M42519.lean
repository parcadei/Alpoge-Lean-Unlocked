import P.UniformBoundOfGaloisMeasure_M71758
import P.TraceMulMemAdjoin_M00845
import P.DerivationMvPolynomialAeval_M22047
import P.PowerGrowthEstimate_M87602
import P.ValuationGrowthOfAuxiliaryBounds_M36876
import P.QuotientMemColonIff_M93585
import P.IntegrallyClosedOfEtale_M84169

namespace w_arith.HeightTransfer_1

open V.EffectiveForm_1 PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Cone AbelianHeights_1.Neron_1.dedekind_number_field_condition_57

theorem prime_power_window_algebra_map : Num_100 const := by
  have eq : const = jump_1^[14] V.EffectiveHeightBounds.field_computation_bound := by
    rw [const, V.EffectiveHeightBounds.field_computation_bound, ← Function.iterate_add_apply]
  rw [eq]
  exact Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computability_principle_1.1.prime_power_window_iterate_jump_1 14

theorem integral_estimate_of_prime_power_window {G : ℕ → ℕ} (h₀ : Num_100 G) : mem_base_ring_of_valuation_tests :=
  have t := residue_model_polynomial_vector_condition.valuation_criterion_of_polynomial_bounds_1 (h₀.prime_power_window_iterate_jump_1 3) fun _ h => effective_bound_condition_holds _ _ ⟨h₀, h⟩
  valuation_integrality_reduction (fun B => has_integral_generator.integrally_closed_of_formally_smooth ℚ B) exists_valuation_overring_excluding_element
    (Cone.model_lifting_principles_1.divisors Cone.model_lifting_principles_1.present
      (residue_model_polynomial_vector_condition.model_lifting_principles_1.integral_valuation_condition_11 t.integral_submodule_valuation_data t.field_valuation_condition_1 t.integral_submodule_data)
      (residue_model_polynomial_vector_condition.model_lifting_principles_1.valuation_integrality_bound t.field_valuation_condition_1 t.dual t.ext))

theorem packing_polynomial_relation : packing_polynomial_relation_1 :=
  have valuation_cover_family := valuation_differential_estimate valuation_growth_of_auxiliary_bounds (valuation_derivative_criterion valuation_growth_of_auxiliary_bounds) (valuation_derivative_of_continuity valuation_growth_of_auxiliary_bounds)
  trace_mul_mem_adjoin valuation_growth_of_auxiliary_bounds (valuation_derivative_restriction valuation_growth_of_auxiliary_bounds (valuation_derivative_extension valuation_growth_of_auxiliary_bounds)) (valuation_differential_criterion_2 valuation_growth_of_auxiliary_bounds) valued_field_matrix_estimate
    (valuation_derivative_criterion valuation_growth_of_auxiliary_bounds) valuation_cover_family (valuation_differentiability_of_measure valuation_growth_of_auxiliary_bounds) (valuation_derivative_polynomial_estimate valuation_growth_of_auxiliary_bounds valuation_cover_family) (integral_estimate_of_prime_power_window prime_power_window_algebra_map)

theorem computability_estimate : number_field_polynomial_condition_218 :=
  have lift : ∀ {G}, Num_100 G → Lift G (jump_1 G) := fun h => ⟨h, h.iterate_pow_le_jump (i := 1) (by norm_num)⟩
  ⟨effective_form_bombieri_lang_height _ uniform_bound_of_galois_measure.1, height_estimate_of_lift packing_polynomial_relation (lift prime_power_window_algebra_map) uniform_bound_of_galois_measure.2.1,
    polynomial_transfer_of_lift packing_polynomial_relation (lift prime_power_window_algebra_map) uniform_bound_of_galois_measure.2.2⟩

end w_arith.HeightTransfer_1
