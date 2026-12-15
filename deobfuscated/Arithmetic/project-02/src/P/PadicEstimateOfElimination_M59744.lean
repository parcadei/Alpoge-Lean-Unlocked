import P.PolynomialWittLift_M40554
import P.IsTermGroupedCoefficients_M56307

open MvPolynomial
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 ConstantTuple_1

theorem padic_estimate_of_elimination (h₁ : MultivariateElimination.witt_lift_polynomial_family_condition) (h₂ : MultivariateElimination.witt_lift_polynomial_relation_condition) (h₃ : MultivariateElimination.witt_lift_polynomial_degree_condition) {B : ℕ → ℕ → ℕ → ℕ}
    (eq_zero_of_grid_vanishing : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ weight_filtration_submodule _ _ (integer_witt_lift p _ ω) 1 θ) → Q = 0) :
    uniform_ternary_bound B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I _ => ?_
  have exists_weighted_homogeneous_monic_relation : D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_weight_submodule_iff.2 fun a ha => by
      have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
      have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
      linarith
  have h0 := eq_zero_of_grid_vanishing d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_loc_23822 exists_weighted_homogeneous_monic_relation)
    fun ω h => h₃ p _ ι dep d n Ξ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end w_arith.AllDegreesForm_1.DifferentialHypotheses
