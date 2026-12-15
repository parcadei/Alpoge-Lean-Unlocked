import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem residue_matrix_condition_holds_2 : residue_matrix_condition_2 := by
  intro G h_le_420 h_loc_21030 h_le_1259 L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have hV := hM.toCompatibleValuationReductions
  have g1 := fun i => ((h_le_420 L Ω F t hB X b).2 S M.toResidueValuationFamily hV i).2.1
  obtain ⟨coeff_single_one_mul_2, nat_cast_le_self_indexed_pow, h_loc_12340, -⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  obtain ⟨exists_uniform_arithmetic_bound_1, exists_uniform_valuation_constant_1, -⟩ := h_le_1259 L Ω F t hB X b S M hM β
  obtain ⟨h_loc_13692, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz h_loc_12340
  have is_regular_det_of_prime_regular : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.monodromy_comparison_condition) (e : Ω), M.v γ.1 u = 1 → γ.2.finrank_le_sum_local_contributions 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.toResidueValuationFamily.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have level_ne_one : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.red_sub h1.le hle, hV.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl, map_sub, map_one]
        ring
      have tendsto_inv_pow_at_top_zero : γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.to_add_valuation_1 _ _ _ _ _ _ (γ.2.constant_regular_at_place hC.field_algebra_condition _) (γ.2.place_order_antitone zero_le_one h2)
      have r1 := γ.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        level_ne_one (r1 ▸ (γ.2.place_val_eq_zero_iff hC tendsto_inv_pow_at_top_zero).mpr (.inl h))
      have add_le_mul_add_div := (hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_sub_le_one h1.le hle)).mpr r2
      exact ⟨nz add_le_mul_add_div, (hV.local_order_eq_reduction_order hC hR _ add_le_mul_add_div).trans ((γ.2.value_ne_zero_iff_order_eq_zero hC r2 tendsto_inv_pow_at_top_zero).mp (r1 ▸ level_ne_one)), fun _ => add_le_mul_add_div⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.order_eq_of_small_difference hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.order_algebra_map_eq_zero_2 hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.adj_100 β).1 u = 1 ∧ (S.adj_100 β).2.finrank_le_sum_local_contributions 1 (M.red (S.adj_100 β).1 u - 1) := by
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    swap
    · rw [S.not_mem_iff_fixed.mp hβ]
      exact ⟨hu1, hu2⟩
    have h_loc_3758 : M.toResidueValuationFamily.o Ω β.1 β.2 (M.par β) = 1 := (hV.local_order_eq_reduction_order hC hR _ h_loc_12340).trans hx1
    have h_mem_2506 : M.toResidueValuationFamily.o Ω (S.adj_100 β).1 (S.adj_100 β).2 (M.par β) = -1 := by
      have := hM.embedding_weight_correction hC hR g1 β hx0
      rw [(M.fiber_bound_eq_zero_iff hC hx0 h_loc_13692.1).mpr (exists_uniform_valuation_constant_1 hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) → M.v β.1 a = 1 → M.toResidueValuationFamily.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.adj_100 β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.adj_100 β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have bounded_relation_complexity_of_section_coordinate := (hV.valuation_eq_one_iff_red_ne_zero h2.le).mp h2
      rw [hV.local_order_eq_reduction_order hC hR _ h2] at h3
      have e0 : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a ^ N) = 0 := by rw [β.2.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 bounded_relation_complexity_of_section_coordinate, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.residue_reduction_add _ _ _ hp.le h_loc_12340.le, hV.reduction_pow h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.valuation_neg hC.intermediate_field_polynomial_condition_holds_6, hx1] at e0
        exact one_ne_zero e0
      have spe_100 := (hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_add_le_one_1 hp.le h_loc_12340.le)).mpr e2
      have finite_prime_condition_of_max_valuation_diff := hM.embedding_weight_correction hC hR g1 β (nz spe_100)
      rw [if_pos hβ, hV.local_order_eq_reduction_order hC hR _ spe_100, e1, β.2.order_add_of_order_lt_1 hC (pow_ne_zero _ bounded_relation_complexity_of_section_coordinate) (by omega), e0,
        hV.order_eq_of_small_difference hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), h_mem_2506] at finite_prime_condition_of_max_valuation_diff
      have integral_polynomial_hypothesis_of_aux_conditions := M.fiber_bound_nonneg hC (nz spe_100) fun x hx =>
        hC.to_add_valuation_1 _ _ _ _ _ _ (x.place_condition_pow hC (h1 x hx) N) (h_loc_13692.1 x hx)
      omega
    have ou : M.toResidueValuationFamily.o Ω β.1 β.2 u = 0 := (hV.local_order_eq_reduction_order hC hR _ hu1).trans (β.2.order_eq_zero_of_congr_one hC hu2)
    have v2 : M.v (S.adj_100 β).1 u = 1 := by
      have h1 := A u is_regular_det_of_prime_regular hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.inverse_local_contribution hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.order_inv_eq_neg hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have ist_100 := hM.embedding_weight_correction hC hR g1 β hu
    rw [(M.fiber_bound_eq_zero_iff hC hu is_regular_det_of_prime_regular).mpr hu0, if_pos hβ, ou, zero_add, hV.local_order_eq_reduction_order hC hR _ v2] at ist_100
    have s1 := (S.adj_100 β).2.vanishing_order_sub_value hC (a := M.red (S.adj_100 β).1 u) (.inr ist_100.le)
    generalize (S.adj_100 β).2.val (M.red (S.adj_100 β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.modular_multiplier_eq_one (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.valuation_algebra_map_le_one l)
    have hle := (hV.ext (S.adj_100 β).1 _).le.trans (b.valuation_algebra_map_le_one l)
    rw [← hV.map_algebra_map_eq_algebra_map_residue, ← hV.red_sub v2.le hle] at s1
    have h_loc_22919 : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (is_regular_det_of_prime_regular x hx) (x.constant_regular_at_place hC.field_algebra_condition _)
    have a3 := le_antisymm (hV.valuation_sub_le_one v2.le hle) (A _ h_loc_22919 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have le_one_sub_inv_mul := hM.embedding_weight_correction hC hR g1 β a0
    have iterate_two_pow_le_ack := s1.resolve_left ((hV.valuation_eq_one_iff_red_ne_zero a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.local_order_eq_reduction_order hC hR _ a3] at le_one_sub_inv_mul
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.valuation_pow_degree_le_of_total_degree_le a ≠ 0 := by
      by_contra h
      have := (M.fiber_bound_eq_zero_iff hC a0 h_loc_22919).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, dot_product_singleton_words⟩ := coeff_single_one_mul_2 y hy
    obtain ⟨d1, d2, d3⟩ := exists_uniform_arithmetic_bound_1 _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, h_loc_12340, d1]; simp) (by
        rw [hV.order_mul_eq_add_2 hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.order_mul_eq_add_2 hC hR (g1 _) _ a0 hx0,
          hV.order_inv_eq_neg hC hR (g1 _) _ d0, hV.local_order_eq_reduction_order hC hR _ d1, d2, hx1, a1, h_loc_3758]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.intermediate_field_polynomial_condition_holds_6 _ _ x _ _ a0 hx0,
        x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 d0, exists_uniform_valuation_constant_1 hβ x hx]
      have tendsto_inv_pow_at_top_zero := (h_loc_22919 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := h_loc_13692.1 x hx
        have r2 := x.constant_regular_at_place hC.field_algebra_condition (y.val (M.par β))
        have add_le_mul_add_div := (x.value_ne_zero_iff_order_eq_zero hC d0 (x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 r1 r2)).mp (by
          rw [x.val_sub_1 hC r1 r2, x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, sub_ne_zero]
          exact fun h => hxy ((nat_cast_le_self_indexed_pow _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.adj_100 β) _ two.1 two.2 h).2.1
    have a3 := hM.embedding_weight_correction hC hR g1 β a0
    have le_one_sub_inv_mul := M.order_le_fiber_bound hC a0 (fun y hy => y.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (is_regular_det_of_prime_regular y hy) (y.constant_regular_at_place hC.field_algebra_condition _)) hx
    have iterate_two_pow_le_ack := (x.vanishing_order_sub_value hC (is_regular_det_of_prime_regular x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end w_arith.IntermediateFieldIndependence_2.Local_1
