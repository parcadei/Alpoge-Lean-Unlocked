import Mathlib
import P.IsCurveFunctionField_M20694
import P.LocalFactorCongruence_M08580
import P.CardCommonZerosLeOfNotDvd_M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

variable {L : Type} [Field L]

theorem curve_critical_locus_bound [CharZero L] {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) :
    ((affine_ratio_polynomial_locus characteristic_locus ∩ affine_ratio_polynomial_locus (derivative characteristic_locus)).Finite ∧
        (affine_ratio_polynomial_locus characteristic_locus ∩ affine_ratio_polynomial_locus (derivative characteristic_locus)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, characteristic_locus.leadingCoeff.eval x ≠ 0 → (characteristic_locus.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus → (x, y) ∉ affine_ratio_polynomial_locus (derivative characteristic_locus)) →
        {y : L | (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus}.ncard = bivariate_degree_1 characteristic_locus := by
  classical
  refine ⟨?_, ?_⟩
  · have height_bound_scaled_monomial : derivative characteristic_locus ∈ box m m := by
      show degree_of_var_sub_const_le_one (derivative characteristic_locus) ≤ m ∧ bivariate_degree_1 (derivative characteristic_locus) ≤ m
      refine ⟨C.coefficient_degree_le_iff.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.coefficient_degree_le_iff.mp le_rfl (j + 1)).trans h_mem_495.2.2.1
      · exact (natDegree_derivative_le characteristic_locus).trans ((Nat.sub_le _ _).trans h_mem_495.2.2.2.2)
    have hdvd : ¬ characteristic_locus ∣ derivative characteristic_locus := by
      intro h
      have hb : 1 ≤ bivariate_degree_1 characteristic_locus := h_mem_495.2.2.2.1
      have exists_weighted_homogeneous_monic_relation : characteristic_locus.natDegree ≠ 0 := by
        intro h0
        have : bivariate_degree_1 characteristic_locus = 0 := h0
        omega
      have has_matrix_derivative_at_ratio : derivative characteristic_locus ≠ 0 := fun h0 => exists_weighted_homogeneous_monic_relation (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h has_matrix_derivative_at_ratio
      have e2 := natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
      omega
    have hfin : (affine_ratio_polynomial_locus characteristic_locus ∩ affine_ratio_polynomial_locus (derivative characteristic_locus)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := card_common_zeros_le_of_not_dvd h_mem_495 height_bound_scaled_monomial hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := card_common_zeros_le_of_not_dvd h_mem_495 height_bound_scaled_monomial hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc commuting_matrix_polynomial_relation hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = characteristic_locus.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at commuting_matrix_polynomial_relation
    have exists_weighted_homogeneous_monic_relation : f.natDegree = bivariate_degree_1 characteristic_locus := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at exists_weighted_homogeneous_monic_relation
      have := h_mem_495.2.2.2.1
      omega
    have exi_115 : ∀ y, f.eval y = evalEval x y characteristic_locus := fun y => by rw [hf, map_evalRingHom_eval]
    have h_loc_6776 : ∀ y, (derivative f).eval y = evalEval x y (derivative characteristic_locus) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have h_loc_15752 : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, exi_115] at hr
      rw [IsRoot.def, h_loc_6776] at hdr
      exact hno y hr hdr
    have h_loc_4613 : {y : L | (x, y) ∈ affine_ratio_polynomial_locus characteristic_locus} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, exi_115]
      exact Iff.rfl
    rw [h_loc_4613, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup h_loc_15752,
      ← commuting_matrix_polynomial_relation.natDegree_eq_card_roots, exists_weighted_homogeneous_monic_relation]

end NumberFieldPolynomials_1
