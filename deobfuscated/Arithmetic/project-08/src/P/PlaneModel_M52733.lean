module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362
public import P.ExponentGrowthCondition_M95752

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Module Polynomial Corollaries_1.Curves_1

def PlaneModel_1 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g → ∃ (G : F[X][X]) (t y : K), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y ∧ DegreeLe_1 G n

def continuous_subfield_condition_1 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K → RegularFunctionField F K

def extension_degree_set_condition (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → DegreeLe_1 G n →
      {O ∈ poi_100 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        AbcStatement_1.ht a ≤ A * (height_1 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def admissible_degree_set_4 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → DegreeLe_1 G n →
      ∀ J : ℝ, height_1 G ≤ J →
        (N : ℕ∞) < {O ∈ poi_100 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement_1.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), Corollaries_1.Curves_1.IntegralProjectiveFamily G' t' y' ∧ DegreeLe_1 G' n₀ ∧
          height_1 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def intermediate_field_elimination_condition : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ poi_100 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def number_field_extension_condition_65 : Prop := continuous_subfield_condition_1 → place_count_over_values_bound → intermediate_field_elimination_condition

def uniform_northcott_bound : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | AbcStatement_1.ht a ≤ B}.encard ≤ k

def intermediate_height_condition : Prop := w_arith.uniform_boundedness_of_preperiodic_points.dedekind_field_condition → uniform_northcott_bound

def sharp_uniform_mordell_of_local_height : Prop := PlaneModel_1 → intermediate_field_elimination_condition → uniform_northcott_bound → (∀ d : ℕ, extension_degree_set_condition {d}) →
  (∀ d : ℕ, admissible_degree_set_4 {d}) → sharp_uniform_mordell_bound

def uniform_mordell_of_counting_scale : Prop := PlaneModel_1 → extension_degree_set_condition Set.univ → admissible_degree_set_4 Set.univ → uniform_mordell_count_condition

end w_arith.tower_pairing_criterion
