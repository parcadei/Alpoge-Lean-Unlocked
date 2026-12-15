import P.SevenIndexPolynomial_M43128
import P.SevenConstraintIndex_M08980

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (witt_polynomial_submodule lifting_degree_bound arithmetic_growth_bound theta_table_size recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_system_vanishing_condition)

def prime_block_hypotheses (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : witt_vector_ring p) (θ : Fin n → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p)
    (τ : SevenIndexConstraint r → ℝ) : ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) :=
  weighted_poly_filtration p (m + 1) k (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas g₀ θ) s₀ n₀ M) (parameter_index_sequence r) (polynomial_stage_bound_1 q s l m κ) τ
    (recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))

def bounded_degree_certificate : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (SevenIndexConstraint r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ δ = aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h * Q₁ + X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ G * Q₂ +
        (X SevenIndexConstraint.left_index_constraint * X SevenIndexConstraint.auxiliary_variable_polynomial_transform + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c) * Q₃

def polynomial_weight_filtration_estimate : Prop := polynomial_system_vanishing_condition → polynomial_relation_condition_2 → multivariate_degree_bound_3 → mapped_polynomial_mem_witt_relation_span → polynomial_relation_condition_7 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_ring p) (θ : Fin q → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) h ∈ witt_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
    disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) ∈
      (prime_block_hypotheses p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        witt_relation_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k (witt_constraint_polynomials_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
      weight_filtration_1 p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ)

def weighted_ideal_estimate_1 : Prop := mapped_polynomial_mem_witt_relation_span → bounded_degree_certificate →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_ring p) (θ : Fin q → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform) ^ polynomial_stage_bound_1 q s l m κ 1} ⊔
        witt_relation_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k (witt_constraint_polynomials_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h)}) *
      weight_filtration_1 p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ)

def block_weight_filtration_membership : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
      disjoint_average_norm_dist_bounds p (block_index r m) K (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈ weight_filtration_1 p (block_index r m) K 1 (theta_table_size 1 q r s l m κ : ℝ) ∧
      disjoint_average_norm_dist_bounds p (block_index r m) K (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈
        weight_filtration_1 p (block_index r m) K τ (recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r) 1)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
