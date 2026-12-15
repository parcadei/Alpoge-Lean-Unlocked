module
public import P.SemilinearDegreeTransfer_M90914

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def mapped_polynomial_mem_witt_relation_span : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (ρ j)) ∈ witt_relation_span p K r m k ρ

def mv_polynomial_expansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (i : Fin d),
    (witt_relation_span p K r m k (ρ i)).map (box_slices p K d r m i).toLinearMap ≤ witt_polynomial_span p K d r m k ρ ∧
    (∀ f : MvPolynomial (SevenIndexConstraint r) K,
      box_slices p K d r m i (disjoint_average_norm_dist_bounds p (block_index r m) K f) = disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : SevenIndexConstraint r → ℝ) (x : ℝ) (Q : Pol_101 K (block_index r m)), Q ∈ weight_filtration_1 p (block_index r m) K τ x →
      box_slices p K d r m i Q ∈ weight_filtration_1 p (polynomial_multi_index d r m) K (fun y => τ y.1) x

def polynomial_factorization_condition : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (SevenIndexConstraint r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i =
        enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ G * Q₂ + scalar_coordinate_polynomial K d r c i * Q₃

def univariate_reduction_condition : Prop :=
  ∀ (K : Type) [Field K] (d r mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    auxiliary_coefficient_polynomial_1 K d r mem_of_pow_mem_2 E h δ d = ∏ i, X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ coordinate_degree_bound d mem_of_pow_mem_2 E δ i

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
