import P.ThetaConstant_M01788

namespace NumberFieldEmbeddings_1

open Eff_100 NumberFieldPolynomials_2

def finite_index_hypothesis : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, uniform_ideal_bound_condition g M d k D A

def finite_family_condition_14 : Prop := ∀ (K : Equ_100) (X : Abe_100 K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ WittCoordinateLift X σ), AbelianUniformizationCondition (U := U) t u

def finite_family_and_uniform_binary_implications : Prop := finite_family_condition_14 ∧
  (ValuationIntegralityCriterion → divisible_level_degree_height_bounds ∧ finite_index_hypothesis ∧ ∀ g d, uniform_binary_condition fun g' d' => g' = g ∧ d' ≤ d) ∧
    (number_field_polynomial_condition_19 → number_field_ideal_condition_7 ∧ (uniform_binary_condition fun _ _ => True) ∧ period_matrix_height_and_relations)

end NumberFieldEmbeddings_1
