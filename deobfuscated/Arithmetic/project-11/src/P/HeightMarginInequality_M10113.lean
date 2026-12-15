import P.Core_M46214

open MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

private theorem two_term_weight_expansion (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : Mat_100 (exponent_vector 2 n)) :
    finrank_adjoin_le_card_of_galois_labels p ω x = ω 0 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) x + ω 1 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) x := by
  simp [adjoint_weight_one_eq_sum, Fin.sum_univ_two, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

private theorem weighted_pair_upper_bound {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (h_loc_13726 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (h_arg_1455 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_arg_1455) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h_loc_13726) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h_loc_13726) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_arg_1455)
      (sub_nonneg.2 h₁)]

private theorem height_margin_inequality {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' lie_bracket_eq_zero_of_ne zero_le_one (by linarith)]

theorem polynomial_vanishing_condition_holds : place_polynomial_vanishing_condition := by
  intro h_loc_21316 h_loc_22298 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [bounded_atlas_submodule, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, h_mem_1051⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have h_loc_15795 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have h_mem_811 : exponent_substitution p K r m P ∈ weight_filtration_1 p _ K 1 k :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 ((h_loc_21316 p K r m).1 1 N P hPN) a ha).trans h_loc_15795
  have h_mem_426 : exponent_substitution p K r m P ∈ weight_filtration_1 p _ K τ (recursive_weight_bound_1 D N κ τ 0) := by
    refine (h_loc_21316 p K r m).1 τ _ P (mem_iff_support_weight_le.2 fun a ha => ?_)
    have h1 := mem_iff_support_weight_le.1 hPN a ha
    have h0 := mem_iff_support_weight_le.1 (hPi 0) a ha
    have h_loc_21736 := mem_iff_support_weight_le.1 (hPi 1) a ha
    rw [two_term_weight_expansion] at h1 ⊢
    rw [recursive_weight_bound_1]
    exact weighted_pair_upper_bound (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h_loc_21736)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_811, h_mem_426⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : place_degree_bound r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (exponent_substitution p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) h_mem_811
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [place_degree_bound] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have wed_100 := h_mem_1051 v ((e : ℕ) + 1) (by omega) (by omega)
  have height_ratio_le := h_loc_22298 p K r m N (place_degree_bound r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN wed_100
    (by simpa [place_degree_bound] using height_margin_inequality hm he hG)
  simpa [exists_alg_closed_valuation_extension] using height_ratio_le

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
