import P.BlockIndex_M33352

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

def complexity_le_parameter_bound : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < pow_mul_unit_identity d r s l m κ ∧ κ < pow_mul_unit_identity d r s l m κ ∧ cross_ratio_block_bound r s l m ≤ pow_mul_unit_identity d r s l m κ

def mapped_polynomial_mem_witt_relation_span : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  disjoint_average_norm_dist_bounds p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (rel r j)) ∈ witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k

def mv_polynomial_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k).map (box_slices p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m i).toLinearMap ≤
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k ∧
    (∀ f : MvPolynomial (IntegralLieBracketBasis r) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), box_slices p _ d r m i (disjoint_average_norm_dist_bounds p (block_index r m) _ f) =
      disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : IntegralLieBracketBasis r → ℝ) (x : ℝ) (Q : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)), Q ∈ weight_filtration_1 p (block_index r m) _ τ x →
      box_slices p _ d r m i Q ∈ weight_filtration_1 p (presentation_degree d r m) _ (fun y => τ y.1) x

def witt_coordinate_lift_weight_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ joint_weight_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ WittCoordinateLift : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m),
    ev (p := p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m) P =
      (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ polynomial_complexity_bound_2 r s l m * WittCoordinateLift ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) 0

def polynomial_family_condition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)))
  (WittCoordinateLift : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → cross_ratio_block_bound r s l m ≤ k →
  P ∈ joint_weight_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m) P =
      (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ polynomial_complexity_bound_2 r s l m * WittCoordinateLift →
  WittCoordinateLift ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_degree_map ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} ⊔
    witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) * weight_filtration_1 p (block_index r m) _ 1 (cross_ratio_block_bound r s l m)

def polynomial_weight_filtration_estimate : Prop := complexity_le_parameter_bound → mapped_polynomial_mem_witt_relation_span → mv_polynomial_expansion → witt_coordinate_lift_weight_bounds → polynomial_family_condition_7 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → pow_mul_unit_identity d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  disjoint_average_norm_dist_bounds p _ (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) h ∈ perturbed_joint_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : IntegralLieBracketBasis r → ℝ, (∀ x, 0 ≤ τ x) →
  disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ 0) ∈
    (bounded_polynomial_subspace_1 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ (recursive_weight_bound d r s l m κ τ) (bilinear_mem_span_of_mem_span d s l m κ) 1 ⊔
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k) * weight_filtration_1 p (presentation_degree d r m) _ 1 ((pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ)

def polynomial_factorization_condition : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (IntegralLieBracketBasis r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (IntegralLieBracketBasis.c, i) ^ δ * X (IntegralLieBracketBasis.m, i) ^ G =
      enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (IntegralLieBracketBasis.c, i) ^ G * Q₂ + polynomial_weight_submodule K d r 4 i * Q₃ + polynomial_weight_submodule K d r 5 i * Q₄

def witt_span_weight_filtration_condition : Prop := mapped_polynomial_mem_witt_relation_span → mv_polynomial_expansion → polynomial_factorization_condition →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → pow_mul_unit_identity d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ (j + 1)) ∈
    (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {(∏ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (X (IntegralLieBracketBasis.c, i))) ^ configuration_permutation_subgroup d κ (j + 1)} ⊔
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k ⊔
      Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ j)}) *
    weight_filtration_1 p (presentation_degree d r m) _ 1 ((pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ)

def coefficient_mem_weight_filtration_condition : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : IntegralLieBracketBasis r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ j) ∈ weight_filtration_1 p (presentation_degree d r m) _ 1 (pow_mul_unit_identity d r s l m κ : ℝ) ∧
  disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ j) ∈
    weight_filtration_1 p (presentation_degree d r m) _ (fun x => τ x.1) (recursive_weight_bound d r s l m κ τ j)

def bounded_polynomial_subspace_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k transfer_of_algebraic_independent_images : ℕ) (τ : IntegralLieBracketBasis r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (presentation_degree d r m)), 1 ≤ d → 2 * transfer_of_algebraic_independent_images ≤ k →
  F 0 ∈ (bounded_polynomial_subspace_1 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ γ g 1 ⊔ witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k) *
    weight_filtration_1 p (presentation_degree d r m) _ 1 (transfer_of_algebraic_independent_images : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {(∏ i, disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (X (IntegralLieBracketBasis.c, i))) ^ g (j + 1)} ⊔
      witt_polynomial_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k ⊔ Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {F j}) * weight_filtration_1 p (presentation_degree d r m) _ 1 (transfer_of_algebraic_independent_images : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_filtration_1 p (presentation_degree d r m) _ 1 (k : ℝ) ∧ F j ∈ weight_filtration_1 p (presentation_degree d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ bounded_polynomial_subspace_1 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ γ g (d + 1)

def univariate_reduction_condition : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  auxiliary_coefficient_polynomial_1 K d r h κ δ d = ∏ i, X (IntegralLieBracketBasis.c, i) ^ shifted_coordinate_degree d κ δ i * X (IntegralLieBracketBasis.m, i) ^ block_coordinate_index_2 d κ i

end w_arith.A
