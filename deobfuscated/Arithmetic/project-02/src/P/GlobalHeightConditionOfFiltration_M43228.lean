import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem global_height_condition_of_filtration : uniform_height_condition_1 := by
  intro _ _ transformed_chart_value k K _ _ _ _ X s b hb L w M Q r f hw _ hQ _ v
  have h0 (ξ : k) : 0 ≤ (⨅ l, v (ξ - b l)) ^ w := pow_nonneg (Real.iInf_nonneg fun _ => v.nonneg _) w
  have h1 := ((transformed_chart_value k _ r (derivation_bound_of_polynomial_system Q f)).2 v (wt v b (fun j => (Q j).val X.x) w) fun j => h0 _).2.1
  have h2 : 0 ≤ valuation_constant v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w) :=
    Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)
  have h3 (Q' : {Q : Fin r → Place_1 k K // ∀ j, frame_place_condition X b L (Q j)}) :
      frame_local_height v X b w f Q'.1 ≤ valuation_constant v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w) := by
    obtain ⟨Q', hQ'⟩ := Q'
    by_cases h : ∀ j, (Q' j).val X.x ∉ Set.range b
    · choose σ hσ using fun j => (hQ.ge ⟨(hQ' j).1, h j, (hQ' j).2⟩ : Q' j ∈ Set.range Q)
      obtain rfl : Q' = fun j => Q (σ j) := funext fun j => (hσ j).symm
      exact h1 σ
    · obtain ⟨j, l, hl⟩ : ∃ j l, b l = (Q' j).val X.x := by simpa using h
      have : ⨅ l, v ((Q' j).val X.x - b l) = 0 := le_antisymm
        (ciInf_le_of_le (Finite.bddBelow_range _) l (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      rw [frame_local_height, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [this, zero_pow hw.ne']), mul_zero]
      exact h2
  refine le_antisymm (Real.iSup_le h3 h2) (Real.iSup_le (fun σ => ?_)
    (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)))
  have h4 (j) : Q j ∈ eq_zero_of_grid_vanishing X b L := hQ.le ⟨j, rfl⟩
  exact le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h3⟩ ⟨fun j => Q (σ j), fun j => ⟨(h4 _).1, (h4 _).2.2⟩⟩ le_rfl

end w_arith.ValuedFieldExtensions_5.Data_1
