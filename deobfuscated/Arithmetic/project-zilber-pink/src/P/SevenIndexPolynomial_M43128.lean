import P.MvPolynomialCoordinateCondition_M29530
import P.PolynomialComplexityBound_M06533

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_family_submodule witt_polynomial_submodule lifting_degree_bound scaled_arithmetic_degree_difference number_field_size_bound_1 arithmetic_growth_bound polynomial_index_count theta_table_size)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3 polynomial_expansion_condition polynomial_system_vanishing_condition relation_term_weight_2 polynomial_complexity_bound_1)
open w_arith.ridout_form_condition (polynomial_atlas_condition)
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def seven_index_polynomial (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (SevenIndexConstraint r) K := ∏ j, X (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ (ex r j - 1)

def polynomial_relation_condition_2 : Prop := witt_atlas_condition → polynomial_relation_hypothesis_3 → multivariate_elimination_condition → multivariate_polynomial_degree_condition → polynomial_expansion_condition → mv_polynomial_coordinate_condition →
  polynomial_atlas_condition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ : ℕ),
    P ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ →
    ∃ WittCoordinateLift : Pol_101 K (block_index r m),
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P -
          idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift ∈
        witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) *
          weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
        WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K τ
          ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)

def multivariate_degree_bound_3 : Prop := witt_atlas_condition → polynomial_relation_hypothesis_3 → multivariate_elimination_condition → multivariate_polynomial_degree_condition → product_of_powers_dvd → polynomial_atlas_condition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ : ℕ),
    P ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ →
    ev K _ (binary_witt_lift_1 p K r m) P ∈
      (Submodule.span K {disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m} ⊔
          witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
        weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ)

def polynomial_relation_condition_7 : Prop := polynomial_system_vanishing_condition → polynomial_relation_condition_2 → multivariate_degree_bound_3 → mapped_polynomial_mem_witt_relation_span →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p _ K h ∈ witt_polynomial_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (WittCoordinateLift A : Fin n → Pol_101 K (block_index r m)),
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
            disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) -
          ∑ j, idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j ∈
        witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) *
          weight_filtration_1 p (block_index r m) K 1 (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weight_filtration_1 p (block_index r m) K 1 κ ∧ WittCoordinateLift j ∈ weight_filtration_1 p (block_index r m) K 1 (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
        (∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
          WittCoordinateLift j ∈ weight_filtration_1 p (block_index r m) K τ
            ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)) ∧
        WittCoordinateLift j ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ number_field_size_bound_1 s l m} ⊔
            witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
          weight_filtration_1 p (block_index r m) K 1 (4 * polynomial_complexity_bound_1 q r s l m κ : ℝ)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
