import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem modular_independence_finsupp_span : modular_surjectivity_criterion := by
  intro hC L K _ _ _ _ X E hE h_loc_1907 P hP
  have hI := hC.algebraic_extension_condition_1
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  set D : CartierDivisor L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (1 : ℤ) : CartierDivisor L K) = 1 := by
    simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have h_loc_13957 : (2 : ℤ) * prime_matrix_condition_of_siegel_geometry L K ≤ D.finrank_adjoin_le_card_of_galois_labels := by
    rw [hD, CartierDivisor.support_partial_degree_add, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 L K X, hs1]
    rw [CartierDivisor.support_partial_degree_add, hC.algebraic_extension_condition_2 L K X] at h_loc_1907
    linarith
  have hnb := hC.finsupp_condition L K D P h_loc_13957
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : galois_double_theta_translate L (D - Finsupp.single P 1) < galois_double_theta_translate L D := by
    refine lt_of_le_of_ne (theta_translate_mono hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra eva_108
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm eva_108), sub_zero]
  rw [hQP] at hQ
  have tan_101 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_loc_12698 : P.valuation_pow_degree_le_of_total_degree_le q < -((D - Finsupp.single P 1 : CartierDivisor L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have has_independent_restrictions := (P.filtration_iff_le_valuation tan_101).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_loc_12698
  have h_loc_19178 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hDz, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  have hw0 : (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_loc_8439 hDz)
  have h_loc_5385 : P.valuation_pow_degree_le_of_total_degree_le (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) = 0 := by
    rw [hM L K P _ _ tan_101 hw0, P.valuation_exponent_pow hM (div_ne_zero h_loc_8439 hDz), P.ord_div hM h_loc_8439 hDz, hz]
    push_cast
    omega
  have wed_100 : P.val (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) ≠ 0 :=
    (P.value_ne_zero_iff_order_eq_zero hC (mul_ne_zero tan_101 hw0) (Or.inr h_loc_5385.ge)).2 h_loc_5385
  refine ⟨(P.val (q * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.exists_integral_fraction_of_valuation_le_one hC _ (Or.inr h_loc_5385.ge), inv_mul_cancel₀ wed_100]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
