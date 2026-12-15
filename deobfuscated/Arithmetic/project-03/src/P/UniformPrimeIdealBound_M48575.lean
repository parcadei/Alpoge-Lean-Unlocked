module
public import P.IndexedCoefficients_M97343

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open NumberField Module Polynomial Corollaries_1.Curves_1

def ideal_approximation_condition (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (coefficient_index_type n)) (f : coefficient_index_type n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g →
      ∀ (G : F[X][X]) (t y : K), IntegralProjectiveFamily G t y → DegreeLe_1 G n → polynomial_index_relation I f (indexed_coefficients n G) →
        ∀ J : ℝ, height_1 G ≤ J →
          (N : ℕ∞) < {O ∈ poi_100 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            AbcStatement_1.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), IntegralProjectiveFamily G' t' y' ∧ DegreeLe_1 G' n₀ ∧
            height_1 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def ideal_degree_bound_condition (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (coefficient_index_type n)) (f : coefficient_index_type n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g →
      ∀ (G : F[X][X]) (t y : K), IntegralProjectiveFamily G t y → DegreeLe_1 G n → polynomial_index_relation I f (indexed_coefficients n G) →
        {O ∈ poi_100 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement_1.ht a ≤ A * (height_1 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def arithmetic_root_condition : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (coefficient_index_type n), ℘.IsPrime → ∃ f ∉ ℘, ideal_approximation_condition 𝒟 g n₀ n A η ℘ f) → ideal_approximation_condition 𝒟 g n₀ n A η ⊥ 1

def arithmetic_coefficient_condition_4 : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (coefficient_index_type n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ideal_degree_bound_condition 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ideal_degree_bound_condition 𝒟 g n N A ⊥ 1

def admissible_degree_set_1 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (coefficient_index_type n), ℘.IsPrime → ∃ f ∉ ℘, ideal_approximation_condition 𝒟 g n₀ n A η ℘ f

def uniform_prime_ideal_bound (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (coefficient_index_type n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ideal_degree_bound_condition 𝒟 g n N A ℘ f

def coefficient_exclusion_or_prime_local_family : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    IsCurveFunctionField F K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = g → IntegralProjectiveFamily G t y → DegreeLe_1 G n → ¬ polynomial_index_relation ℘ f (indexed_coefficients n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (prime_local_ring ℘) K) (t y : K), IsCurveFunctionField (prime_local_ring ℘) K ∧
    Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry (prime_local_ring ℘) K = g ∧ IntegralProjectiveFamily (prime_local_polynomial ℘) t y

def degree_set_height_condition (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (prime_local_ring ℘) K] (t y : K),
    IsCurveFunctionField (prime_local_ring ℘) K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry (prime_local_ring ℘) K = g → IntegralProjectiveFamily (prime_local_polynomial ℘) t y →
      ∃ f ∉ ℘, ideal_approximation_condition 𝒟 g n₀ n A η ℘ f

def degree_set_bound_condition (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (prime_local_ring ℘) K] (t y : K),
    IsCurveFunctionField (prime_local_ring ℘) K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry (prime_local_ring ℘) K = g → IntegralProjectiveFamily (prime_local_polynomial ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ideal_degree_bound_condition 𝒟 g n N A ℘ f

def arithmetic_degree_condition_2 : Prop := ∀ 𝒟 : Set ℕ, coefficient_exclusion_or_prime_local_family → degree_set_height_condition 𝒟 → admissible_degree_set_1 𝒟

def arithmetic_height_condition_5 : Prop := ∀ 𝒟 : Set ℕ, coefficient_exclusion_or_prime_local_family → degree_set_bound_condition 𝒟 → uniform_prime_ideal_bound 𝒟

end w_arith.tower_pairing_criterion
