import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_support_estimate : matrix_norm_condition_2 := by
  intro T hV blo_104 L _ S γ n hB hn
  have hC := T.exists_map_of_projective_relations.has_100
  obtain ⟨hd, -, hgen, h_le_8549, h_arg_5286, h_loc_2874, -⟩ := T.exists_map_of_projective_relations.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => h_loc_2874 n 0 y (fun _ _ => rfl)
  have h_exists_58 : ∀ β ∈ S.level_seven_fiber_relations, ∃ y ∈ S.FilteredRationalSection n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have h_loc_13390 : β ∈ S.filtration_data_of_injective_cast := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (h_arg_5286 hB β h_loc_13390).2 hβ
    obtain ⟨-, eva_108, -⟩ := h_le_8549 β h_loc_13390 h2
    obtain ⟨y, hy, wed_100⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using eva_108) (by omega)
    exact ⟨y, hy, by rw [wed_100 β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have h_exists_38 : ∀ β ∈ S.filtration_data_of_injective_cast, ∃ y ∈ S.FilteredRationalSection n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact h_exists_58 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have pri_108 : S.adj_100 β ∈ S.level_seven_fiber_relations :=
        Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, wed_100⟩ := h_exists_58 _ pri_108
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) wed_100
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast
  · exact h_exists_38 _ hγ
  by_cases hpos : 0 < S.d j
  · exact (blo_104 L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : prime_matrix_condition_of_siegel_geometry L (S.K j) = 0 := (hB.1 j).2 h0
  have com_102 : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp com_102
  obtain ⟨h_mem_1963, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, wed_100⟩ := h_exists_38 _ h_mem_1963
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply wed_100
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.place_val_eq_zero_iff hC (P.local_contribution_bound_zero 0)).mpr (P.local_contribution_bound_zero 1)
  have hR := (hC.algebraic_extension_condition_1 L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : CartierDivisor L (S.K i) := hol_100 L (y i) + (n • (S.X i).K + n • S.component_divisor i) with hD
  have h_loc_19178 : ∀ R : Place_1 L (S.K i), D R = R.valuation_pow_degree_le_of_total_degree_le (y i) + (n * (S.X i).K R + n * S.component_divisor i R) := by
    intro R
    simp [hD, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy0]
  have h_le_7408 : ∀ R : Place_1 L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.filtration_iff_le_valuation hy0).mp (hR R)
    simp at this
    rw [h_loc_19178]
    linarith
  have h_le_7129 : D.finrank_adjoin_le_card_of_galois_labels = 0 := by
    rw [hD, CartierDivisor.support_partial_degree_add, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field,
      hC.algebra_condition_12 L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := rfl
    rw [CartierDivisor.support_partial_degree_add] at this
    rw [← mul_add, ← this, h0]
    ring
  have h_loc_16574 : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum at h_le_7129
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => h_le_7408 R).mp h_le_7129 Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, h_loc_20591⟩ := hgen ⟨i, Q⟩
  have h_ne_zero_42 : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have h_loc_11950 : Q.valuation_pow_degree_le_of_total_degree_le (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.intermediate_field_polynomial_condition_holds_6 L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hg0]
    change Q.valuation_pow_degree_le_of_total_degree_le (y i) + n * Q.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, Q⟩) = 0
    rw [h_loc_20591]
    rw [h_loc_19178] at h_loc_16574
    change Q.valuation_pow_degree_le_of_total_degree_le (y i) + n * ((S.X i).K Q + S.component_divisor i Q) = 0
    linarith
  exact (Q.value_ne_zero_iff_order_eq_zero hC h_ne_zero_42 ((Q.filtration_iff_le_valuation h_ne_zero_42).mpr h_loc_11950.ge)).mpr h_loc_11950

end w_arith.ValuedFieldExtensions_5.Loc
