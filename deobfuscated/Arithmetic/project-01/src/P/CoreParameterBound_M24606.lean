module
public import P.PointedExtensionSubstitution_M20765

@[expose] public section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open w_arith.V.CoprimeSumHypotheses w_arith.One

def core_parameter_bound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def auxiliary_power_growth : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxiliary_monomial_count_bound N s' W ≤ core_parameter_bound a g ∧ pointed_extension_degree_bound N g W D l' ≤ core_parameter_bound a g ∧
    2 * (reconstruction_degree_sum_bound N g W D l' + 1) * (auxiliary_monomial_count_bound N s' W * pointed_extension_degree_bound N g W D l' + 1) ≤ core_parameter_bound a g ∧
    monomial_count_bound_1 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ core_parameter_bound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ core_parameter_bound a g ∧
    core_parameter_bound a g ≤ power_growth_bound a g

def arithmetic_height_reduction_2 : Prop := polynomial_degree_hypothesis → pointed_polynomial_specialization_condition → polynomial_image_condition → polynomial_fiber_condition → polynomial_degree_condition_155 → auxiliary_power_growth →
  siegel_generator_step_growth_transfer

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
