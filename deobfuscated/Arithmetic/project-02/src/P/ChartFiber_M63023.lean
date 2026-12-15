import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem chart_fiber : archimedean_place_condition_1 := by
  intro hC L K _ _ _ hK T hT
  have not_countable_image_ball : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.group_scheme_of_fiber_conditions
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : Place_1 L K, P.valuation_pow_degree_le_of_total_degree_le f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le f := by
    intro f hf
    have pair_eq_code_of_equality : f ≠ 0 := fun h => not_countable_image_ball f hf 0 (by rw [h, map_zero])
    have h := (hC.divisor_degree_1 L K f (not_countable_image_ball f hf)).2
    rw [hf, IntermediateField.finrank_top, CartierDivisor.divisor_degree_1, Finsupp.sum, Nat.cast_one] at h
    simp only [holomorphic_order_eq_valuation_exponent hC.algebraic_relation pair_eq_code_of_equality] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (hol_100 L f).support.erase P) fun Q _ => le_max_left 0 (-Q.valuation_pow_degree_le_of_total_degree_le f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (hol_100 L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.valuation_pow_degree_le_of_total_degree_le f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (holomorphic_order_eq_valuation_exponent hC.algebraic_relation pair_eq_code_of_equality Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (not_countable_image_ball T hT c)
  have adjoint_relation_of_local_coordinates : T ≠ 0 := by simpa using z 0
  obtain ⟨I, ist_101, ite_101⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [Place_1.valuation_exponent_inv_3 _ hC.intermediate_field_polynomial_condition_holds_6 (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.valuation_pow_degree_le_of_total_degree_le (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using ist_101
    · rw [sub_eq_add_neg, I.order_add_of_order_lt_1 hC adjoint_relation_of_local_coordinates, ist_101]
      rw [I.valuation_neg hC.intermediate_field_polynomial_condition_holds_6, hC.field_algebra_condition _ _ I c hc, ist_101]
      norm_num
  have fin : ∀ l c, (P l).valuation_pow_degree_le_of_total_degree_le (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.field_algebra_condition _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).order_add_of_order_lt_1 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.vanishing_order_sub_value hC (.inr (ite_101 Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq L K T (not_countable_image_ball T hT)
    have h := hC.algebraic_extension_condition_2 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, CartierDivisor.finrank_adjoin_le_card_of_galois_labels,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.field_extension_condition_11 _ _ _ Q T⁻¹ (by rw [Q.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 adjoint_relation_of_local_coordinates, ist_101, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.valuation_neg hC.intermediate_field_polynomial_condition_holds_6, Q.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (pow_ne_zero 2 adjoint_relation_of_local_coordinates), Q.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 adjoint_relation_of_local_coordinates, ist_101]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.field_extension_condition_11 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, Place_1.neighborhood_condition_prod _ hC.intermediate_field_polynomial_condition_holds_6]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
