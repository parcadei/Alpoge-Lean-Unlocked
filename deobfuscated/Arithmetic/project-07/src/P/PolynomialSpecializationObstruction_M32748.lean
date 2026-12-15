module
public import P.UniformPrimeIdealBound_M48575

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial Corollaries_1.Curves_1

def number_field_polynomial_degree_bound_1 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (prime_local_ring ℘) K) (t y : K), IntegralProjectiveFamily (prime_local_polynomial ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      IntegralProjectiveFamily G t y → DegreeLe_1 G n → ¬ polynomial_index_relation ℘ f (indexed_coefficients n G)

def polynomial_specialization_obstruction : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (prime_local_ring ℘) K] (t y : K), IntegralProjectiveFamily (prime_local_polynomial ℘) t y → ¬ IsCurveFunctionField (prime_local_ring ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → IntegralProjectiveFamily G t' y' → DegreeLe_1 G n → ¬ polynomial_index_relation ℘ f (indexed_coefficients n G)

def number_field_polynomial_bound_52 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (coefficient_index_type n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (prime_local_ring ℘) K] (t y : K), IntegralProjectiveFamily (prime_local_polynomial ℘) t y → IsCurveFunctionField (prime_local_ring ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → IntegralProjectiveFamily G t' y' → DegreeLe_1 G n → polynomial_index_relation ℘ f (indexed_coefficients n G) →
        prime_matrix_condition_of_siegel_geometry F K' = prime_matrix_condition_of_siegel_geometry (prime_local_ring ℘) K

def number_field_polynomial_bound_56 : Prop := number_field_polynomial_degree_bound_1 → polynomial_specialization_obstruction → number_field_polynomial_bound_52 → coefficient_exclusion_or_prime_local_family

end w_arith.tower_pairing_criterion
