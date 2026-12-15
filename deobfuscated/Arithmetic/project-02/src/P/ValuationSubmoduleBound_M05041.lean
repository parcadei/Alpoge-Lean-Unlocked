import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem valuation_submodule_bound_2 : pairing_cone_and_finite_valuation_criterion := by
  intro G hS h_loc_21030 h_le_1259 hR hVx
  have cl := G.has_100
  suffices h : local_section_principle_1 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.gen X β) = X.K x) ∧
      M.complex_differentiable_iff_antilinear_zero X (-1) β.1 (M.gen X β) = 1 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.filtration_data_of_injective_cast → M.gen X (S.adj_100 β) = -M.gen X β ∧ β.2.finrank_le_sum_local_contributions 1 (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · have := (h L Ω F t hB X b S M hM (S.adj_100 β)).2.1
      rwa [(h4 hβ).1, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, neg_div, Valuation.map_neg] at this
    · rwa [S.not_mem_iff_fixed.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.toCompatibleValuationReductions
  have basic : ∀ γ : S.monodromy_comparison_condition, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.monodromy_comparison_condition, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.filtration_data_of_injective_cast then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.filtration_data_of_injective_cast then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [AnalyticLocalSection.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.rec_101 cl.algebraic_extension_condition_3
  have hu0 := β.2.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero v1.le).1 v1
  obtain ⟨d1, shifted_commutator_sandwich_eq_zero⟩ := (S.X β.1).canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 β.2 ho
  have hrf : M.cusp_norm_bounds X (-1) (M.gen X β) β.1 =
      (if β ∈ S.filtration_data_of_injective_cast then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [AnalyticLocalSection.cusp_norm_bounds, e, hV.reduction_div_of_unit hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, AnalyticLocalSection.cusp_norm_bounds, zpow_one]
    split_ifs <;> simp [hV.pow_succ_le_sup]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have eva_108 : M.cusp_norm_bounds X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have h_loc_11950 : β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.ord_div cl.intermediate_field_polynomial_condition_holds_6 eva_108 (hgen β).1, (hgen β).2, hcusp, hrf, shifted_commutator_sandwich_eq_zero]
    split_ifs
    · rw [β.2.ord_div cl.intermediate_field_polynomial_condition_holds_6 hr0 d1, ho]
      ring
    · rw [one_div, β.2.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 d1]
      ring
  refine ⟨fun x hx => ?_, by rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, e, map_div₀, hn, basic, div_one], h_loc_11950, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.field_extension_condition_11 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, AnalyticLocalSection.gen]
    split_ifs with hβ
    · rw [x.ord_div cl.intermediate_field_polynomial_condition_holds_6 hx0 (hD β), (h_le_1259 L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [AnalyticLocalSection.gen, AnalyticLocalSection.gen, if_pos hβ, if_pos (S.adjoint_mem_iff.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.polynomial_algebra_condition_2 L _ (S.X β.1) β.2 _ hr0
    rw [cl.algebra_condition_2 L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.ord_div cl.intermediate_field_polynomial_condition_holds_6 d1 hr0, ho, shifted_commutator_sandwich_eq_zero]; omega)), ho] at h1
    have h2 : (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.exists_bounded_homogeneous_reduction / (S.X β.1).D β.2.exists_bounded_homogeneous_reduction := by
      rw [hrf, FiniteFieldFamily.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.vanishing_order_sub_value cl (β.2.inverse_local_contribution cl (div_ne_zero eva_108 (hgen β).1) h_loc_11950)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.inv_sub_one_mem_of_sub_one_mem cl h3

end w_arith.IntermediateFieldIndependence_2.Local_1
