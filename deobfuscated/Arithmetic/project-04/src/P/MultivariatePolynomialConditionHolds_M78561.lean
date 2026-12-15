import P.TrivialPolynomialReduction_M00775
import P.HermitianPairingEqTwiceNormSq_M04901

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro h_lt_654 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I hI => ?_
  have exists_weighted_homogeneous_monic_relation : D p K I Q ∈ weight_filtration_1 p dep K 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ four_parameter_polynomial_complexity_bound d n M) →
      D p K I Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_weight_submodule_iff.2 fun a ha => by
    have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
    have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (number_field_polynomial_property.hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) (D p K I Q) ∈ weight_filtration_1 p (exponent_vector d n) K 1 (M * θ) :=
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (number_field_polynomial_property.eval_mem_degree_filtration hn h_loc_23822 exists_weighted_homogeneous_monic_relation) a ha).trans hN
  have h0 := h_lt_654 d n M p hp K θ _ hθ hsub fun ω h => number_field_polynomial_property.eval_mem_witt_weight_filtration hn ω (hind ω h)
  rw [← number_field_polynomial_property.eval_subst_and_chain_rule hn z, h0, map_zero]

end w_arith.MultivariatePolynomialCoefficients
