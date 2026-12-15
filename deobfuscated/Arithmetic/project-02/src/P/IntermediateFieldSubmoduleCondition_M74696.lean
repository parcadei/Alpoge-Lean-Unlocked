import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220
import P.WeightSingle_M68894

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

theorem intermediate_field_submodule_condition : valued_field_extension_condition_9 := by
  intro h_loc_4634 h_loc_18421 h_le_986 h_loc_22298 hI h_loc_1639 int_109 hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : CartierDivisor k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have h_le_6634 : E.finrank_adjoin_le_card_of_galois_labels = 0 := by rw [hE, CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.weight_single_1, CartierDivisor.weight_single_1]; ring
  have hl := h_le_986 k F E (by rw [h_le_6634, hg]; norm_num)
  rw [h_le_6634, hg] at hl
  have eva_108 : galois_double_theta_translate k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  rw [hI k F] at hxE
  have has_independent_restrictions : ∀ R : Place_1 k F, -(E R) ≤ R.valuation_pow_degree_le_of_total_degree_le x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : Place_1 k F, (hol_100 k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (hol_100 k x + E) R := by
      intro R; rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent int_109 hx0]; have := has_independent_restrictions R; omega
    have hsum : (hol_100 k x + E).finrank_adjoin_le_card_of_galois_labels = 0 := by rw [CartierDivisor.support_partial_degree_add, h_loc_1639 k F x hx0, h_le_6634]; ring
    intro R
    by_contra hlo_118
    have hmem : R ∈ (hol_100 k x + E).support := Finsupp.mem_support_iff.mpr hlo_118
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact hlo_118 this
  have h_loc_6646 : ∀ R : Place_1 k F, R.valuation_pow_degree_le_of_total_degree_le x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent int_109 hx0] at this; omega
  have h_loc_5202 : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have h_le_784 : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have h_loc_3017 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.valuation_pow_degree_le_of_total_degree_le x = 1 := by rw [h_loc_6646, h_loc_5202]; norm_num
  have hxQ : Q.valuation_pow_degree_le_of_total_degree_le x = -1 := by rw [h_loc_6646, h_le_784]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [h_loc_6646, h_loc_3017 R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, h_loc_23654⟩ := h_loc_22298 k F x hnc
  have h_loc_17739 : hol_100 k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [holomorphic_order_eq_valuation_exponent int_109 hx0, h_loc_6646, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (hol_100 k x).divisor_degree_1 = 1 := by
    rw [h_loc_17739]
    unfold CartierDivisor.divisor_degree_1
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at h_loc_23654
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast h_loc_23654.symm)

end w_arith.IntermediateFieldIndependence_2
