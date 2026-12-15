import P.GeneratedFunctionAlgebra_M06266
import P.ReductionBounds_M55320
import P.LocalNumberFieldEstimate_M25263

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.X
open finite_scale_index
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def analytic_map_differential_bound := homogeneous_point_criterion_1 F number_field_polynomial_bound.matrix_index_family
def period_function_space_2 : Prop := ∀ D n R, prime_finset_condition_6.has_valuation_pullback_bounds R D → D.n ≤ n → n ≤ R → number_field_polynomial_bound.period_function_space_2 S D n (F R)
def prime_parameter := field_tower_property F (number_field_polynomial_bound.finite_matrix_bound_3 S)
def differential_valuation_of_height_growth : Prop := ∀ D R, HeightGrowthBounds D R → Top.is_admissible_form D → polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → prime_finset_condition_6.has_valuation_pullback_bounds (F R) D
def analytic_differentiability_condition_38 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], HeightGrowthBounds D R → Top.is_admissible_form D → 2 < r₀ → r₀ ≤ R → ArithmeticPolynomial_4.LatticeSpanningWitness S D (F R) r₀
end PolynomialMethods.X
