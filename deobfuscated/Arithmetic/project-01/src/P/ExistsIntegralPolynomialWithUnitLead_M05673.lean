import P.ModelLiftingPrinciples_M96061

noncomputable section

open Polynomial

namespace w_arith.dyadic_derivation_condition.ValuationExtension_2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_integral_polynomial_with_unit_lead {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : O.valuation ε = 1) (h_le_4105 : IsAlgebraic E ε) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1 := by
  classical
  set P := minpoly E ε
  have hP0 : P ≠ 0 := minpoly.ne_zero h_le_4105.isIntegral
  have hPε : aeval ε P = 0 := minpoly.aeval E ε
  obtain ⟨i0, mul_vec_mem_kernel, hmax⟩ := P.support.exists_max_image (fun i => O.valuation (P.coeff i : L))
    (nonempty_support_iff.mpr hP0)
  set c := P.coeff i0
  have hc : c ≠ 0 := mem_support_iff.mp mul_vec_mem_kernel
  have extension_size_le : (c : L) ≠ 0 := by exact_mod_cast hc
  have hvc : O.valuation (c : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr extension_size_le
  set a : ℕ → E := fun i => c⁻¹ * P.coeff i with ha
  have triple_fst_le_card_mul : ∀ i, O.valuation (a i : L) ≤ 1 := by
    intro i
    by_cases hi : i ∈ P.support
    · have h := hmax i hi
      simp only [ha, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hvc), mul_one]
      exact h
    · simp [ha, notMem_support_iff.mp hi]
  have h_loc_14100 : a i0 = 1 := inv_mul_cancel₀ hc
  set N := P.natDegree
  set S := (Finset.range (N + 1)).filter (fun j => O.valuation (a j : L) = 1)
  have h_mem_1855 : i0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, h_loc_14100]
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_mem_supp i0 mul_vec_mem_kernel), by simp⟩
  set d := S.max' ⟨i0, h_mem_1855⟩
  have h_mem_842 : d ∈ S := S.max'_mem _
  have h_le_4383 : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h_mem_842).1)
  have h_loc_15804 : O.valuation (a d : L) = 1 := (Finset.mem_filter.mp h_mem_842).2
  have hgt : ∀ j, d < j → O.valuation (a j : L) < 1 := by
    intro j hj
    refine lt_of_le_of_ne (triple_fst_le_card_mul j) fun h1 => ?_
    by_cases h_le_4657 : j ≤ N
    · have h_mem_2158 : j ∈ S := by simp [S, h_le_4657, h1]
      exact absurd (S.le_max'     j h_mem_2158) (not_le.mpr hj)
    · have h0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp h_le_4657)
      simp [ha, h0] at h1
  set Q : E[X] := ∑ i ∈ Finset.range (d + 1), monomial i (a i)
  have one_sub_commutes_ad : ∀ i, Q.coeff i = if i ≤ d then a i else 0 := by
    intro i
    simp [Q, coeff_monomial]
  refine ⟨Q, fun i => ?_, ?_, ?_⟩
  · rw [one_sub_commutes_ad]
    split_ifs
    · exact (O.valuation_le_one_iff _).mp (triple_fst_le_card_mul i)
    · simp
  · have eventually_det_norm_controls_sum : a d ≠ 0 := by
      intro h0
      simp [h0] at h_loc_15804
    have exists_weighted_homogeneous_monic_relation : Q.natDegree = d := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun M hM => ?_) ?_
      · rw [one_sub_commutes_ad]
        simp [not_le.mpr hM]
      · rw [one_sub_commutes_ad]
        simpa using eventually_det_norm_controls_sum
    rw [leadingCoeff, exists_weighted_homogeneous_monic_relation, one_sub_commutes_ad]
    simpa using h_loc_15804
  · have hQe : aeval ε Q = ∑ i ∈ Finset.range (d + 1), (a i : L) * ε ^ i := by
      simp [Q, map_sum, aeval_monomial]
    have hsum : ∑ i ∈ Finset.range (N + 1), (a i : L) * ε ^ i = 0 := by
      have h := congrArg (fun y => (c : L)⁻¹ * y) hPε
      simp only [aeval_eq_sum_range, Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ha, Algebra.smul_def, mul_assoc]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h_le_4383), ← hQe] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow, hε, one_pow, mul_one]
    exact hgt i (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)

end w_arith.dyadic_derivation_condition.ValuationExtension_2
