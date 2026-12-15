import P.MappedPolynomialMemWittRelationSpan_M63488

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

def idempotent_equation (r : ℕ) : MvPolynomial (IntegralLieBracketBasis r) ℤ := exists_uniform_valuation_bound_of_is_algebraic r 0 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 1) + X IntegralLieBracketBasis.loc_100 ^ r * exists_uniform_valuation_bound_of_is_algebraic r 1 * X (IntegralLieBracketBasis.q 2))
def idempotent_polynomial (r : ℕ) : MvPolynomial (IntegralLieBracketBasis r) ℤ := exists_uniform_valuation_bound_of_is_algebraic r 1 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 0) - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_uniform_valuation_bound_of_is_algebraic r 0 * X (IntegralLieBracketBasis.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def vector_covector_operator : Pol_101 K (block_index r m) →ₐ[K] Pol_101 K (block_index r m) :=
  ev (p := p) K (block_index r m) fun y => if y = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r)
    else if y = IntegralLieBracketBasis.exi_122 then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122 + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r) else exists_universal_support_polynomial p (block_index r m) K y
def triangular_coordinate_shear : Pol_101 K (block_index r m) →ₐ[K] Pol_101 K (block_index r m) :=
  ev (p := p) K (block_index r m) fun y => if y = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r)
    else if y = IntegralLieBracketBasis.exi_122 then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122 - aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r) else exists_universal_support_polynomial p (block_index r m) K y
end

def block_relation_term_1 {r m : ℕ} (y : IntegralLieBracketBasis r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

def rational_adjoint_block_condition (p r s l m : ℕ) (a : Mat_100 (block_index r m)) : Prop :=
  1 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ Ari_102.Pri_101.PrimeSupport_2.ex r j →
      (Ari_102.Pri_101.PrimeSupport_2.ex r j - 1) * (cross_ratios_in_subfield m * (l - (2 * s + 1))) * p ^ m ≤ a (block_relation_term_1 (IntegralLieBracketBasis.u v j))

def witt_polynomial_condition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (X ⟨(IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, j), hj⟩) = (witt_lift_of_constraints p _ r m 0).coeff j ∧
    triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (X ⟨(IntegralLieBracketBasis.exi_122, j), hj⟩) = (witt_lift_of_constraints p _ r m 1).coeff j) ∧
  (∀ (y : IntegralLieBracketBasis r) (j : ℕ) (hj : j < m + 1), y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients → y ≠ IntegralLieBracketBasis.exi_122 →
    triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)), 0 ≤ x → Q ∈ weight_filtration_1 p (block_index r m) _ 1 x →
    triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (block_index r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)), 0 ≤ y → Q ∈ weight_filtration_1 p (block_index r m) _ 1 x →
    Q ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) y →
    vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (block_index r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) y

def polynomial_specialization_condition_55 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)))
  (WittCoordinateLift : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ joint_weight_filtration p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m) P =
      (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ polynomial_complexity_bound_2 r s l m * WittCoordinateLift →
  ∀ a ∈ (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m WittCoordinateLift).support, rational_adjoint_block_condition p r s l m a

def equivariant_polynomial_condition : Prop := mapped_polynomial_mem_witt_relation_span → witt_polynomial_condition_7 → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)),
  2 ≤ r → 2 * s + 1 ≤ l → cross_ratio_block_bound r s l m ≤ k →
  Q ∈ weight_filtration_1 p (block_index r m) _ 1 (((r + 1) * (2 * cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) ((2 * cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q).support, rational_adjoint_block_condition p r s l m a) →
  Q ∈ (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_degree_map ^ (cross_ratios_in_subfield m * (l - (2 * s + 1)))} ⊔
    witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) * weight_filtration_1 p (block_index r m) _ 1 (cross_ratio_block_bound r s l m)

def polynomial_atlas_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (WittCoordinateLift : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)),
  2 ≤ r → 2 * s + 1 ≤ l → WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) →
  WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) →
  WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) →
  WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) →
  WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) 0 →
  WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ 1 (((r + 1) * (2 * cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ) ∧
    WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) ((2 * cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ)

def polynomial_presentation_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (WittCoordinateLift h_arg_9987 : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)),
  (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ g * WittCoordinateLift = (idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p _ r m IntegralLieBracketBasis.loc_100) ^ g * h_arg_9987 → WittCoordinateLift = h_arg_9987

theorem prime_submodule_bound_2 (hR : mapped_polynomial_mem_witt_relation_span) (h_loc_24376 : witt_polynomial_condition_7) (h_ne_zero_275 : polynomial_specialization_condition_55) (hA : equivariant_polynomial_condition) (hF : witt_coordinate_lift_weight_bounds) (h_finite_24 : polynomial_atlas_condition_3)
    (hU : polynomial_presentation_condition_3) : polynomial_family_condition_7 := by
  intro p _ r s l m k P WittCoordinateLift hr hl hp hk hP hE
  obtain ⟨h_arg_9987, hle_121, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : WittCoordinateLift = h_arg_9987 := hU p r m (polynomial_complexity_bound_2 r s l m) WittCoordinateLift h_arg_9987 (hE.symm.trans hle_121)
  subst e
  obtain ⟨h_loc_7169, h_loc_9581⟩ := h_finite_24 p r s l m WittCoordinateLift hr hl h1 h2 h3 h4 h5
  exact hA hR h_loc_24376 p r s l m k WittCoordinateLift hr hl hk h_loc_7169 h_loc_9581 (h_ne_zero_275 p r s l m P WittCoordinateLift hr hl hp hP hE)

end w_arith.A
