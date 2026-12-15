module
public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
namespace PolynomialConversion
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem weighted_degree_add_const (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => τ l + δ) a = finrank_adjoin_le_card_of_galois_labels p τ a + δ * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end PolynomialConversion

open Ari_102.Pri_101.PolynomialElimination_2 in
theorem prime_field_estimate : arithmetic_polynomial_system_condition := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [mem_iff_support_weight_le] at h1 h2 ⊢
  intro a ha
  have e1 : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : finrank_adjoin_le_card_of_galois_labels p τ a ≤ γ := h2 a ha
  rw [PolynomialConversion.weighted_degree_add_const]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end w_arith
