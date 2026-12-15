module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M39135

@[expose] public section

noncomputable section
namespace Corollaries_1.ArithmeticBasis_1
open Finset Fintype

def DifferentialExactnessHypotheses : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, weighted_sum_condition A b → weighted_norm_mul_le b Z ≤ L) → valuation_compatible_subalgebra A Z L) ∧
  (valuation_compatible_subalgebra A Z L → 0 ≤ L → ∀ b, weighted_sum_condition A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → weighted_norm_mul_le b Z ≤ L * √(lie_word_functional_of_graph_condition b Y) ^ #I)

def finite_distribution_condition : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  derivation_scalar_integrality 2 A 1 ∧ ∀ n, ∃ M, derivation_scalar_integrality n A M ∧ ∀ M', derivation_scalar_integrality n A M' → M ≤ M'

def FrameFields : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  derivation_scalar_integrality (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, finite_set_weight A b s ^ 2 ≤ M * ∏ i, paired_integrals_eq_diagonal (b i) A

def finite_family_condition : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → derivation_scalar_integrality (2 * l) A M → derivation_scalar_integrality (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → finite_point_family_condition_1 A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      valuation_compatible_subalgebra A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → valuation_compatible_subalgebra A Z √(M₀ * M))

open Classical in
def finite_counting_condition_1 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - weighted_indicator_distance ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def finite_entropy_condition : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, weighted_indicator_distance ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with weighted_indicator_distance ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def SeparatingFormFamily : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def analytic_sequence_condition : Prop := ∀ (K : Type) [Field K] (X : WeightedValuationFamily K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, weighted_indicator_distance ω χ u u' = X.size (u / u')

def invariant_family_cardinality_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, valuation_pow_degree_le_of_total_degree_le (X.val p) (z b) ≤ valuation_pow_degree_le_of_total_degree_le (X.val p) (z a)) ∧ ∃ b ≠ a, valuation_pow_degree_le_of_total_degree_le (X.val p) (z a) ≤ valuation_pow_degree_le_of_total_degree_le (X.val p) (z b)

def HasLargeHeight_1 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.tuple_height z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def finite_information_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |valuation_pow_degree_le_of_total_degree_le (X.val p) (z a) - valuation_pow_degree_le_of_total_degree_le (X.val p) (z b)| ≤
      2 * submodule_le_of_prime_scale (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.disjoint_average_norm_dist_bounds (∑ j ∈ τ, z j))

def finite_partition_condition_2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | valuation_pow_degree_le_of_total_degree_le (X.val p) (z i) ≠ 0} ≤ 2 → |valuation_pow_degree_le_of_total_degree_le (X.val p) (z a) - valuation_pow_degree_le_of_total_degree_le (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.local_exponent_sum_sub_correction S (∑ j ∈ τ, z j) (z i) p

def polynomial_system_elimination_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.eventually_transfer_to_alg_closed_fields (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.finite_place_height_1 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.operator_family_lipschitz_bound S (∑ j ∈ τ, z j) (z i)

def finite_probability_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), derivation_scalar_integrality (card ι) A M → weighted_sum_condition A b → finite_point_family_condition_1 A Z → 0 < V →
  0 < t → (∀ p ∉ S, lie_word_functional_of_graph_condition b {u ∈ A | X.size u < 2 * V ∧ valuation_pow_degree_le_of_total_degree_le (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.tuple_height z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.finite_place_height_1 S I z) →
    weighted_norm_mul_le b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * lie_word_functional_of_graph_condition b (X.indicator_transform_at_six A r V)

def finite_concentration_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.SmoothHomogeneousPresentation A l q B M M₀ → card ι = 2 * l → weighted_sum_condition A b →
  finite_point_family_condition_1 A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, vector_length_condition l z ∧ V ≤ X.tuple_height z ∧ X.tuple_height z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.operator_family_lipschitz_bound S (∑ j ∈ τ, z j) (z i)) →
    weighted_norm_mul_le b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * lie_word_functional_of_graph_condition b (X.indicator_transform_at_six A r V)

def finite_averaging_condition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.SmoothHomogeneousPresentation A l q B M M₀ → card ι = 2 * l →
  parameter_size_condition_1 (2 * l) ρ r t q → weighted_sum_condition A b → finite_point_family_condition_1 A Z → 1 ≤ V →
  (∀ z ∈ Z, vector_length_condition l z ∧ V ≤ X.tuple_height z ∧ X.tuple_height z < 2 * V ∧ V ≤ ρ * X.eventually_transfer_to_alg_closed_fields (z i₀) z) →
    weighted_norm_mul_le b Z ≤ linear_add_sqrt_bound (2 * l) r t B M M₀ * lie_word_functional_of_graph_condition b (X.indicator_transform_at_six A r V)

def admissible_field_set : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.SmoothHomogeneousPresentation A l q B M M₀ → card ι = 2 * l →
  parameter_size_condition_1 (2 * l) ρ r t q → weighted_sum_condition A b → finite_point_family_condition_1 A Z →
  (∀ z ∈ Z, vector_length_condition l z ∧ 2 * X.tuple_height z ≤ ρ * (1 + X.eventually_transfer_to_alg_closed_fields (z i₀) z)) →
    weighted_norm_mul_le b Z ≤ √(B * M₀ * M) + linear_add_sqrt_bound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def auxiliary_valuation_data : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : WeightedValuationFamily K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.SmoothHomogeneousPresentation A l q B M M₀ → card ι = 2 * l →
  parameter_size_condition_1 (2 * l) ρ r t q → weighted_sum_condition A b → finite_point_family_condition_1 A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, vector_length_condition l z ∧ 2 * X.eventually_transfer_to_alg_closed_fields o z ≤ ρ * (1 + X.eventually_transfer_to_alg_closed_fields (z i₀) z)) →
    weighted_norm_mul_le b Z ≤ √(B * M₀ * M) + linear_add_sqrt_bound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def RankLevelSizeBounds : Prop := ∀ n : ℕ, 4 ≤ n → parameter_size_condition_1 n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def exists_basis_change_with_small_factor : Prop := ∀ (K : Type) [Field K] (X : WeightedValuationFamily K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.SmoothHomogeneousPresentation A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → derivation_scalar_integrality (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def PadicPointProximity : Prop := ∀ (K : Type) [Field K] (X : WeightedValuationFamily K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.subgroup_growth_condition (2 ^ (120 * l)) B → derivation_scalar_integrality (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def finite_family_condition_42 : Prop := FrameFields → finite_family_condition
def finite_support_condition_2 : Prop := finite_counting_condition_1 → finite_entropy_condition
def finite_partition_condition_1 : Prop := invariant_family_cardinality_condition → HasLargeHeight_1
def finite_product_condition_1 : Prop := invariant_family_cardinality_condition → finite_partition_condition_2
def prime_absolute_value_condition_15 : Prop := finite_information_condition → finite_partition_condition_2 → polynomial_system_elimination_condition
def finite_sum_condition_4 : Prop := DifferentialExactnessHypotheses → finite_probability_condition
def finite_cardinality_condition_6 : Prop := DifferentialExactnessHypotheses → finite_family_condition → HasLargeHeight_1 → finite_concentration_condition
def finite_selection_condition : Prop := polynomial_system_elimination_condition → finite_probability_condition → finite_concentration_condition → finite_averaging_condition
def finite_cover_condition : Prop := DifferentialExactnessHypotheses → finite_family_condition → finite_averaging_condition → admissible_field_set
def finite_uniform_bound : Prop := admissible_field_set → auxiliary_valuation_data
def vojta_condition : Prop := DifferentialExactnessHypotheses → finite_family_condition → finite_entropy_condition → SeparatingFormFamily → analytic_sequence_condition → RankLevelSizeBounds → auxiliary_valuation_data → exists_basis_change_with_small_factor
def padic_proximity_of_siegel_hypotheses : Prop := finite_distribution_condition → exists_basis_change_with_small_factor → PadicPointProximity

end Corollaries_1.ArithmeticBasis_1
