module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem finsupp_bound_of_specialization (hN : exists_finite_nonzero_monomial_weight_sum p) (hU : monomial_weight_sum_tail_bound p) (hL : pair_cost_specialization_condition p) : monomial_weight_sum_inequality p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, eva_108, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, eva_108, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem prime_field_specialization_3 (hB : polynomial_relation_hypothesis p) (hT : polynomial_substitution_condition_26) (hTop : polynomial_iteration_condition_2 p)
    (hC : polynomial_degree_condition_21 p K) (hH : has_polynomial_relation p K) (hE : polynomial_frame_bound p K) (hLog : eval_scaled_variables_identity p K)
    (int_109 : prime_characteristic_field_condition p K) (hN : exists_finite_nonzero_monomial_weight_sum p) (hU : monomial_weight_sum_tail_bound p) (hL : pair_cost_specialization_condition p)
    (h_le_350 : polynomial_family_compatibility p) (hK : polynomial_system_condition_53 K) (hX : eval_jacobian_power_identity p K) (hA : multivariate_polynomial_of_frame_conditions p K) :
    witt_lift_polynomial_condition p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog int_109 (h_le_350 (finsupp_bound_of_specialization p hN hU hL)) hK hX

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
