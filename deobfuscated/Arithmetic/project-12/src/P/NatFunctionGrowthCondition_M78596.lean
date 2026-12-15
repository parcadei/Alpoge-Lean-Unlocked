module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362
public import P.PointSetCondition_M19707

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

def unary_growth_condition_1 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → (poi_100 F K).encard ≤ G (prime_matrix_condition_of_siegel_geometry F K + finrank ℚ F)

def intermediate_field_height_bound_spec (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → G (prime_matrix_condition_of_siegel_geometry F K) < (poi_100 F K).encard →
    ∃ (P : F[X][X]) (t y : K), IntegralProjectiveFamily P t y ∧ DegreeLe_1 P (G (prime_matrix_condition_of_siegel_geometry F K)) ∧
      height_1 P ≤ G (prime_matrix_condition_of_siegel_geometry F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def nat_function_growth_condition_2 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily P t y → DegreeLe_1 P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def field_growth_function_condition (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, AbcStatement_1.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | AbcStatement_1.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def bound_of_lift : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → field_growth_function_condition G'

def integral_height_condition_2 : Prop := ∀ G G' : ℕ → ℕ, theta_locus_at 5 G G' →
  (linear_ideal_degree_growth_condition G → intermediate_field_height_bound_spec G') ∧ (degree_bound_condition_1 G → unary_growth_condition_1 G' ∧ nat_function_growth_condition_2 G')

end Corollaries_1.Curves_1
