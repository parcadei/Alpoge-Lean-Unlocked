module
public import P.MappedPolynomialMemWittRelationSpan_M98386

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def is_polynomial_map_1 : Prop := mapped_polynomial_mem_witt_relation_span → mv_polynomial_expansion → polynomial_factorization_condition →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → theta_table_size d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : BlowupSequenceOpenCover p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ (auxiliary_coefficient_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {(∏ i, disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i))) ^ geometric_stage_bound d q s l m κ (j + 1)} ⊔
        witt_polynomial_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r (arithmetic_growth_bound q m)) ⊔
        Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ (auxiliary_coefficient_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ j)}) *
      weight_filtration_1 p (polynomial_multi_index d r m) _ 1 ((theta_table_size d q r s l m κ / 2 : ℕ) : ℝ)

def binary_form_membership : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (auxiliary_coefficient_polynomial_1 K d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ j) ∈
              weight_filtration_1 p (polynomial_multi_index d r m) K 1 (theta_table_size d q r s l m κ : ℝ) ∧
        disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (auxiliary_coefficient_polynomial_1 K d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ j) ∈
          weight_filtration_1 p (polynomial_multi_index d r m) K (fun x => τ x.1) (recursive_weight_bound_1 d q r s l m κ τ j)

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
