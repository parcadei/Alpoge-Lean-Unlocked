import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem CartierDivisor.degree_nonneg_of_effective {k F : Type} [Field k] [Field F] [Algebra k F] (D : CartierDivisor k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem finsupp_submodule_valuation_condition : valuation_restriction_condition_12 := by
  intro hD int_109 hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra eq_zero_of_rat_mul_integral
  rw [hI k F] at hf
  have hnn : 0 ≤ (hol_100 k f + E).finrank_adjoin_le_card_of_galois_labels := by
    apply CartierDivisor.degree_nonneg_of_effective
    intro P
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent int_109 eq_zero_of_rat_mul_integral]
    have := (hf P).resolve_left eq_zero_of_rat_mul_integral
    omega
  rw [CartierDivisor.support_partial_degree_add, hD k F f eq_zero_of_rat_mul_integral] at hnn
  omega

end w_arith.IntermediateFieldIndependence_2
