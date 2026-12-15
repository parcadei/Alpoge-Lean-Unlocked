module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

def number_field_polynomial_growth_1 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → G (prime_matrix_condition_of_siegel_geometry F K) < (poi_100 F K).encard →
    ∃ (P : F[X][X]) (t y : K), IntegralProjectiveFamily P t y ∧ DegreeLe_1 P (12 * prime_matrix_condition_of_siegel_geometry F K ^ 3) ∧
      height_1 P ≤ G (prime_matrix_condition_of_siegel_geometry F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def polynomial_growth_of_lift : Prop := exponent_growth_condition genus_bound_1 → ∀ G G', Lift G G' → exceptional_height_cardinality_bound G → number_field_norm_condition G →
  linear_ideal_degree_growth_condition G → number_field_polynomial_growth_1 G'

end Corollaries_1.Curves_1
