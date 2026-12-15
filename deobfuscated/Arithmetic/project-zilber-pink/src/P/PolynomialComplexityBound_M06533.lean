module
public import P.RelationTermWeight_M43982
public import P.MappedPolynomialMemWittRelationSpan_M98386
public import P.BivariateCoordinatePolynomial_M67643

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def polynomial_complexity_bound_1 (q r s l m κ : ℕ) : ℕ := theta_table_size 1 q r s l m κ / 16

def witt_constraint_polynomials_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K) :=
  rational_shadow_estimate (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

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
          weight_filtration_1 p (block_index r m) K 1 (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ)

def polynomial_weight_filtration_estimate : Prop := polynomial_relation_condition_7 → polynomial_system_vanishing_condition → polynomial_relation_condition_2 → multivariate_degree_bound_3 → mapped_polynomial_mem_witt_relation_span → mv_polynomial_expansion →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : BlowupSequenceOpenCover p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (h i) ∈
        witt_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ (auxiliary_coefficient_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ 0) ∈
      (weighted_polynomial_subspaces p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r (arithmetic_growth_bound q m)) τ (recursive_weight_bound_1 d q r s l m κ τ)
          (geometric_stage_bound d q s l m κ) 1 ⊔
        witt_polynomial_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r (arithmetic_growth_bound q m))) *
      weight_filtration_1 p (polynomial_multi_index d r m) _ 1 ((theta_table_size d q r s l m κ / 2 : ℕ) : ℝ)

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
