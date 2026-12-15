import P.ConstantH_M44363
import P.PrimitiveElementConstant_M44652
import P.Bounded_M85888
import P.IsAdicCompleteSpanGenerator_M24403
import P.TotalDegreeConstAndCoeffLe_M28530

namespace w_arith.E
open translated_modular_norm

def constantZero_1 : ℕ → ℕ := derivativeConstant_1 ConstantFamily_1.comparisonConstantDiagonal_1 auxiliaryConstant_1
def exists_preimage_of_mem_degree_zero : ℕ → ℕ → ℕ := combined_effective_bound constantZero_1 blockSize_1 F.ideal_complexity_bound ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound ValuationOperatorBounds.auxiliary_scale
def matrix_submodule : ℕ → ℕ := three_pow_at_one exists_preimage_of_mem_degree_zero

def computability_hypothesis : Prop := finite_family_growth_condition_1 ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound ValuationOperatorBounds.auxiliary_scale

section
variable (hD : weighted_residue_sum_error_bound ConstantFamily_1.comparisonConstantDiagonal_1) (hP : packing_function_condition_1 auxiliaryConstant_1) (h₁ : constant_m_growth_of_packing) (h₂ : packing_polynomial_conjecture) (h₃ : finsupp_integer_weight_compatibility) (hO : block_size_condition blockSize_1)
  (hF : is_field_bound F.ideal_complexity_bound) (hA : number_field_polynomial_condition_17) (hc : computability_hypothesis)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem etale_solution_reciprocal (d n : ℕ) : AbcStatement_1.EtaleSolution d (1 / (n + 1)) (exists_preimage_of_mem_degree_zero d n) :=
  etale_solution_combined_bound (derivative_constant_polynomial_bound hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem natural_inequality_matrix_submodule (hN : natural_inequality_of_tower_bound) (n : ℕ) : AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (matrix_submodule n) :=
  hN n _ (etale_solution_reciprocal hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem abc_of_valuation_operator_bounds (continuous_dbar_norm_sq_sum : Computable ConstantFamily_1.comparisonConstantDiagonal_1) (coordinate_transform : computable_auxiliary_and_derivative_constants) (h_mem_1919 : Computable blockSize_1) (cF : Computable₂ F.ideal_complexity_bound)
    (cm : Computable ValuationOperatorBounds.level_bound) (arithmetic_analytic_parametrization_base_change : Computable ValuationOperatorBounds.auxiliary_scale) (hN : natural_inequality_of_tower_bound) : AbcStatement_1.rational_abc_inequality_4 ∧ AbcStatement_1.computable_natural_inequality_threshold :=
  have isa_101 : Computable₂ exists_preimage_of_mem_degree_zero := computable_combined_bound_3 _ (coordinate_transform.2 _ _ continuous_dbar_norm_sq_sum coordinate_transform.1) h_mem_1919 cF cm arithmetic_analytic_parametrization_base_change
  ⟨⟨exists_preimage_of_mem_degree_zero, isa_101, etale_solution_reciprocal hD hP h₁ h₂ h₃ hO hF hA hc⟩, matrix_submodule, computable_polynomial_bound_1 isa_101, natural_inequality_matrix_submodule hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end w_arith.E
