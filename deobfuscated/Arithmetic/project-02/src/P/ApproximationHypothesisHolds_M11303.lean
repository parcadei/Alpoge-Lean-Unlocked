import P.InvariantPolynomialFamilyDescent_M57882
import P.IsDomainTensorAdjoinIndependent_M59941

open w_arith.Hyperbolic_1.PolynomialExtension_2

namespace w_arith.Hyperbolic_1

theorem approximation_hypothesis_holds : approximation_hypothesis := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B int_109 hc hB a1 O hO
  classical
  by_contra eva_108
  push Not at eva_108
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (eval_section_at_point ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨eventually_eq_of_equal_invariants⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (eval_section_at_point ξ t (G j)) < O.valuation (eval_section_at_point ξ t (F a0)) :=
    fun j => (eva_108 j).trans_le (ha0 a1 (Finset.mem_univ _))
  have height_cons_one_le_sum : O.valuation (eval_section_at_point ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt eventually_eq_of_equal_invariants)
  have eq_zero_of_rat_mul_integral : eval_section_at_point ξ t (F a0) ≠ 0 := fun h0 => height_cons_one_le_sum (by rw [h0, map_zero])
  refine invariant_polynomial_family_descent hD (fun B _ _ _ _ => is_reduced_complex_tensor k B) int_109 hc hB O hO a0 eq_zero_of_rat_mul_integral
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 height_cons_one_le_sum)).2 (hlt j)

end w_arith.Hyperbolic_1
