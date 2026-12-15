import P.BlockIndex_M33352
import P.WeightSingle_M81211

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

namespace PolynomialComposition_1

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem weighted_degree_eq_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section polynomial_atlas_of_integral_idempotents
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem polynomial_atlas_of_integral_idempotents {Q : Pol_101 K (block_index r m)} (ω : IntegralLieBracketBasis r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) A)
    (h2 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) A)
    (h3 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) B)
    (h4 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) B)
    (h5 : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) 0) :
    Q ∈ weight_filtration_1 p (block_index r m) K ω (ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * A + ω IntegralLieBracketBasis.exi_122 * A + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * B + ω IntegralLieBracketBasis.loc_100 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x + ω IntegralLieBracketBasis.exi_122 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} x + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
      {IntegralLieBracketBasis.exists_bounded_projective_scaling} x +
      ω IntegralLieBracketBasis.loc_100 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} x + (∑ y, ω y) * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x)
    have power_growth_estimate_of_le_pow := mul_nonneg (hω IntegralLieBracketBasis.exi_122) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exi_122} x)
    have polynomial_bound_by_sixth_power := mul_nonneg (hω IntegralLieBracketBasis.exists_bounded_projective_scaling) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.exists_bounded_projective_scaling} x)
    have eight_mul_sq_le_add_three_cube := mul_nonneg (hω IntegralLieBracketBasis.loc_100) (MultivariatePolynomials_1.coefficient_bound_nonneg {IntegralLieBracketBasis.loc_100} x)
    have mixed_sum_le_cube := mul_nonneg hS (MultivariatePolynomials_1.coefficient_bound_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x)
    by_cases hx : x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} (IntegralLieBracketBasis.exists_polynomial_circuit_coefficients : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at n1 ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} (IntegralLieBracketBasis.exi_122 : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at power_growth_estimate_of_le_pow ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling} (IntegralLieBracketBasis.exists_bounded_projective_scaling : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at polynomial_bound_by_sixth_power ⊢; linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} (IntegralLieBracketBasis.loc_100 : IntegralLieBracketBasis r) = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [this] at eight_mul_sq_le_add_three_cube ⊢; linarith
    · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x = 1 := by
        show (if x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at mixed_sum_le_cube ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have e : finrank_adjoin_le_card_of_galois_labels p (fun x => ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x + ω IntegralLieBracketBasis.exi_122 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} x + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
      {IntegralLieBracketBasis.exists_bounded_projective_scaling} x +
      ω IntegralLieBracketBasis.loc_100 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} x + (∑ y, ω y) * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) x) a =
      ω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) a + ω IntegralLieBracketBasis.exi_122 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122}) a + ω IntegralLieBracketBasis.exists_bounded_projective_scaling * finrank_adjoin_le_card_of_galois_labels p
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling}) a +
      ω IntegralLieBracketBasis.loc_100 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100}) a + (∑ y, ω y) * finrank_adjoin_le_card_of_galois_labels p
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ)) a := by
    simp only [weighted_degree_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h1 a ha) (hω IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)
  have mul_106 := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h2 a ha) (hω IntegralLieBracketBasis.exi_122)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h3 a ha) (hω IntegralLieBracketBasis.exists_bounded_projective_scaling)
  have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h4 a ha) (hω IntegralLieBracketBasis.loc_100)
  have connected_invariant_open_comparison := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h5 a ha) hS
  have := adjoint_bound_mono (p := p) hle a
  rw [e] at this
  linarith

end polynomial_atlas_of_integral_idempotents

end PolynomialComposition_1

end w_arith.A
