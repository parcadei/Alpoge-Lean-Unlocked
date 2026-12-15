module
public import P.DimensionDegreeBound_M83363

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial Corollaries_1.Curves_1

def field_polynomial_condition_12 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → IntegralProjectiveFamily (X ^ 2 - C f) t y → IsCurveFunctionField k K

def polynomial_field_condition_1 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      plane_parametrization_condition k t y⁻¹ ∧ plane_parametrization_condition k t (t * y⁻¹)

def polynomial_field_condition_20 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → IntegralProjectiveFamily (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ 2 ≤ prime_matrix_condition_of_siegel_geometry k K

def field_polynomial_property : Prop :=
  absolute_value_valuation_compatibility_5 → reduced_period_basis_and_differential_laws → field_polynomial_condition_12 → polynomial_field_condition_1 → polynomial_field_condition_20

def uniform_polynomial_bound_of_growth : Prop :=
  exists_integral_model_1 → polynomial_field_condition_20 → ∀ G : ℕ → ℕ, nat_function_growth_condition_2 G → squarefree_sextic_solution_card_bound (G 7)

end Corollaries_1.ArithmeticHeights_1
