import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem mvpoly_absolute_value_bound : mv_polynomial_restriction := by
  intro G h_loc_21030 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  obtain ⟨coeff_single_one_mul_2, nat_cast_le_self_indexed_pow, h_loc_12340, -⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.AdjointInvariantProjector b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, h_loc_12340]; exact h.1), h_loc_12340]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.witt_reduction_eq_iff (A ξ h).le h_loc_12340.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.value_ne_zero_iff_order_eq_zero hC (fun h => by simp [h] at h_loc_12340) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (coeff_single_one_mul_2 x hx).1.2 hβ
  let Z := (hC.algebraic_relation Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.valuation_pow_degree_le_of_total_degree_le a)
  have m1 : ∀ ξ ∈ m.support, M.AdjointInvariantProjector b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (coeff_single_one_mul_2 y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have dot_product_singleton_words : x.valuation_pow_degree_le_of_total_degree_le a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy eva_108 => Finsupp.single_eq_of_ne fun h =>
        eva_108 ((nat_cast_le_self_indexed_pow _ (coeff_single_one_mul_2 x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.valuation_pow_degree_le_of_total_degree_le (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.intermediate_field_polynomial_condition_holds_6 _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 d1]
      congr 1
      split_ifs with h
      · rw [← h, (coeff_single_one_mul_2 x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.constant_regular_at_place hC.field_algebra_condition ξ
        rw [(x.value_ne_zero_iff_order_eq_zero hC d1 (x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 r1 r2)).mp, mul_zero]
        rwa [x.val_sub_1 hC r1 r2, x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, sub_ne_zero]
  refine ⟨dot_product_singleton_words, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, dot_product_singleton_words]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end w_arith.IntermediateFieldIndependence_2.Local_1
