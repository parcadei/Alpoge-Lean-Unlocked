module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
open NumberField Module Polynomial IntermediateField AbcStatement_1 Corollaries_1.Curves_1

def determinant_absolute_value_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IntegralProjectiveFamily G t y → DegreeLe_1 G n →
    (poi_100 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (poi_100 k K).encard + c) ∧ prime_matrix_condition_of_siegel_geometry k K ≤ c

def exponent_growth_condition (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ prime_matrix_condition_of_siegel_geometry k K → ∃ (G : k[X][X]) (t y : K), IntegralProjectiveFamily G t y ∧ DegreeLe_1 G (n (prime_matrix_condition_of_siegel_geometry k K))

def CountingScaleBounds (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → IntegralProjectiveFamily (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe_1 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height_1 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def extension_error_condition (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → prime_matrix_condition_of_siegel_geometry F K = g →
    IntegralProjectiveFamily (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe_1 G (n g) → height_1 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IntegralProjectiveFamily (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe_1 G' (n g) ∧
        height_1 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height_1 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def LocalHeightEstimates : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def intermediate_field_condition_94 : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → w_arith.V.admissible_error_bound 𝒟 err → CountingScaleBounds 𝒟 err

def field_degree_growth_condition (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → w_arith.V.admissible_error_bound 𝒟 err → extension_error_condition n 𝒟 err

def sharp_uniform_mordell_of_local_height : Prop := determinant_absolute_value_condition → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => C * (1 + L)) → (∀ d, extension_error_condition n {d} fun C L => C * (1 + L)) → sharp_uniform_mordell_bound

def uniform_mordell_of_counting_scale : Prop := determinant_absolute_value_condition → ∀ n, exponent_growth_condition n →
  (CountingScaleBounds Set.univ fun C L => C * (1 + L)) → (extension_error_condition n Set.univ fun C L => C * (1 + L)) → uniform_mordell_count_condition

def sharp_uniform_mordell_of_polynomial_conditions : Prop := LocalHeightEstimates → uniform_mordell_count_condition → sharp_uniform_mordell_count_1

def local_absolute_value_bound_5 : Prop := determinant_absolute_value_condition → LocalHeightEstimates → ∀ n, exponent_growth_condition n →
  (∀ d, CountingScaleBounds {d} fun C L => L + C) → (∀ d, extension_error_condition n {d} fun C L => L + C) → sharp_mordell_count_condition_1

def polynomial_root_condition : Prop := determinant_absolute_value_condition → sharp_mordell_count_condition_1 → uniform_plane_curve_point_bound

end w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
