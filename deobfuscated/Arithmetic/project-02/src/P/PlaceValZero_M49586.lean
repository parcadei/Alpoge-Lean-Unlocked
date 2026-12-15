import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

theorem finite_valuation_result_1 : valued_extension_main_condition := by
  intro cl hK hC hS hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β a hT hβ exists_bounded_automorphy_factor_1 huniq
  have K := hK L Ω F b S V hb hV
  have ScaledLaurentMonomialData := hC L Ω F b S V hb hV f hT.full
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have first : ∀ β', V.ReciprocalAffineCharts Ω f β β' → S.analytic_growth_bound_of_local_estimates β' = V.height_estimate_of_quartic_duplication Ω β' (X.x - algebraMap Ω F a) - 1 := by
    intro γ hγ
    obtain ⟨π, hπ, hz⟩ := hT.vert γ.1
    have hr : algebraMap Ω F (π.2 - π.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 hπ).2.2.symm
    obtain ⟨c, hc⟩ := K.scale γ.1 _ ht
    have e : c • (X.x - algebraMap Ω F a) = (c * (π.2 - π.1)) • V.z γ.1 + algebraMap Ω F (c * (π.1 - a)) := by
      rw [hz, scaled_ball_mean_le_integral]
      simp only [Algebra.smul_def, map_mul]
      field_simp
      simp only [map_sub]
      ring
    have eva_108 := exists_bounded_automorphy_factor_1 γ hγ
    rw [K.eq_dehomogenization_of_homogeneous_iff γ _ c hc, e] at eva_108 ⊢
    rw [e] at hc
    generalize c * (π.2 - π.1) = u at hc eva_108
    generalize c * (π.1 - a) = w at hc eva_108
    have huw : b u ≤ 1 ∧ b w ≤ 1 := by
      by_cases hu : u = 0
      · rw [hu, zero_smul, zero_add, hV.ext] at hc
        simp [hu, hc]
      · have e' : u • V.z γ.1 + algebraMap Ω F w = u • (V.z γ.1 - algebraMap Ω F (-(w / u))) := by
          have : algebraMap Ω F u ≠ 0 := by simpa using hu
          simp only [Algebra.smul_def, map_neg, map_div₀]
          field_simp
          ring
        have hbu : b u ≠ 0 := by simpa using hu
        rw [e', K.smul, (K.integral_valuation_presentation γ.1 _).2, Valuation.map_neg, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
          mul_div_cancel₀ _ hbu] at hc
        exact max_le_iff.1 hc.le
    obtain ⟨u', hu'⟩ := hb.residue _ huw.1
    obtain ⟨w', hw'⟩ := hb.residue _ huw.2
    have h1 := (hV.frame γ.1).1
    rw [hV.residue_reduction_add _ _ _ (by rw [K.smul]; exact mul_le_one' huw.1 h1) (by rw [hV.ext]; exact huw.2),
      K.residue_algebra_map_mul _ _ _ _ hu' h1, K.const _ _ _ hw', (hV.frame γ.1).2] at eva_108 ⊢
    refine (hD L _ (S.X γ.1) γ.2).2.2 u' w' (fun h => eva_108 ?_) eva_108
    rw [h, zero_smul, zero_add]
    by_cases hw : w' = 0
    · rw [hw, map_zero, γ.2.valuation_eq_exp_neg_order]
    · exact cl.field_algebra_condition _ _ _ _ hw
  refine ⟨first, ?_⟩
  have slope := hS L Ω F b S V hb hV f β _ hT.full hβ ht
  have fin := exists_scalar_iterate cl (V.SubspaceDivisorData b f β) ht
  have up : ∀ y, V.SubspaceDivisorData b f β y → y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) = 0 → X.K y = 0 := fun y hy h0 => by
    by_contra eva_108
    have hreg : y.finrank_le_sum_local_contributions 0 X.x := by
      simpa using cl.to_add_valuation_1 _ _ y 0 _ _ (Or.inr h0.ge) (y.constant_regular_at_place cl.field_algebra_condition a)
    have := y.vanishing_order_sub_value cl hreg
    rw [huniq y hy hreg (hT.exists_integral_tuple_nonvanishing y hreg eva_108), y.filtration_iff_le_valuation ht] at this
    omega
  have e1 : fin.toFinset.filter (V.SubspaceDivisorData b f β) = fin.toFinset := Finset.filter_true_of_mem fun y hy => by
    simpa using (fin.mem_toFinset.1 hy).1
  have e2 : (ScaledLaurentMonomialData.fin β).toFinset.filter (V.ReciprocalAffineCharts Ω f β) = (ScaledLaurentMonomialData.fin β).toFinset :=
    Finset.filter_true_of_mem fun y hy => (ScaledLaurentMonomialData.fin β).mem_toFinset.1 hy
  rw [finsum_eq_sum_filter _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, h'⟩,
    finsum_eq_sum_filter (V.ReciprocalAffineCharts Ω f β) _ _ fun y h _ => (ScaledLaurentMonomialData.fin β).mem_toFinset.2 h, e1, e2] at slope
  rw [ResidueValuationFamily.up, ResidueValuationFamily.exists_prime_le_of_derivative_det_not_mem, ResidueValuationFamily.o097893,
    finsum_eq_sum_filter _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, fun h0 => h' (up y h h0)⟩,
    finsum_eq_sum_filter (V.ReciprocalAffineCharts Ω f β) _ _ fun y h _ => (ScaledLaurentMonomialData.fin β).mem_toFinset.2 h, e1, e2,
    Set.ncard_eq_toFinset_card _ fin, Set.ncard_eq_toFinset_card _ (ScaledLaurentMonomialData.fin β),
    Finset.sum_congr rfl fun γ hγ => first γ ((ScaledLaurentMonomialData.fin β).mem_toFinset.1 hγ),
    Finset.sum_congr rfl (g := fun y => y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) - 1) fun y hy => ?_]
  · simp only [Finset.sum_sub_distrib, slope, Finset.sum_const, nsmul_one]
    ring
  · have := (hD Ω F X y).2.2 1 (-a) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at this
    exact this (fin.mem_toFinset.1 hy).2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
