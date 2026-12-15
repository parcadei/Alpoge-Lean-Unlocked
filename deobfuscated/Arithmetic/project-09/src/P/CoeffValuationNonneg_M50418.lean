import P.PrimeSubmoduleBound_M80970

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

theorem multi_index_weight_add_1 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => ω₁ l + ω₂ l) a = finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem coeff_valuation_nonneg {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num

theorem support_weight_le {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : Pol_101 K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ weight_filtration_1 p dep K ω γ) {a : Mat_100 dep} (ha : a ∈ Q.support) : finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ := h ha

theorem linear_size_bound (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem prime_arithmetic_criterion : polynomial_atlas_condition_3 := by
  intro p _ r s l m WittCoordinateLift hr hl h1 h2 h3 h4 h5
  constructor
  · rw [mem_iff_support_weight_le]
    intro a ha
    have e1 := support_weight_le h1 ha
    have e2 := support_weight_le h2 ha
    have spe_100 := support_weight_le h3 ha
    have finite_prime_condition_of_max_valuation_diff := support_weight_le h4 ha
    have integral_polynomial_hypothesis_of_aux_conditions := support_weight_le h5 ha
    have hw : ∀ y : IntegralLieBracketBasis r, (1 : IntegralLieBracketBasis r → ℝ) y ≤
        coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_bounded_projective_scaling} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.loc_100} y +
          coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ) y := by
      intro y
      have n1 := coeff_valuation_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) y
      have power_growth_estimate_of_le_pow := coeff_valuation_nonneg ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) y
      have polynomial_bound_by_sixth_power := coeff_valuation_nonneg ({IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (IntegralLieBracketBasis r)) y
      have eight_mul_sq_le_add_three_cube := coeff_valuation_nonneg ({IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r)) y
      have mixed_sum_le_cube := coeff_valuation_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exi_122 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) y = 1 := by
          unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := adjoint_bound_mono (p := p) hw a
    rw [multi_index_weight_add_1, multi_index_weight_add_1, multi_index_weight_add_1, multi_index_weight_add_1] at hm
    have hA := linear_size_bound r s l (cross_ratios_in_subfield m) hr hl
    have hA' : ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [mem_iff_support_weight_le]
    intro a ha
    have e1 := support_weight_le h1 ha
    have e2 := support_weight_le h2 ha
    have hw : ∀ y : IntegralLieBracketBasis r, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) y ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exi_122} y := by
      intro y
      have n1 := coeff_valuation_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) y
      have power_growth_estimate_of_le_pow := coeff_valuation_nonneg ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) y
      by_cases hy : y ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
        · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exi_122 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exi_122 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
          linarith
      · have : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) y = 0 := by
          unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; rw [if_neg hy]
        linarith
    have hm := adjoint_bound_mono (p := p) hw a
    rw [multi_index_weight_add_1] at hm
    have hA' : ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + ((cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) = ((2 * cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end w_arith.A
