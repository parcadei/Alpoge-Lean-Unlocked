module
public import P.SumLocalLogsLe_M91452
public import P.FactorialLeWindowIterate_M54572

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1

open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition in
private theorem valuation_transfer_of_finite_bound (hPL : AbsoluteValueExtensionLaws) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Pol_100.EquivariantRadialContraction G)
    (hC : adapted_basis_valuation_condition G) (hF : Moc_101.finite_log_bound_arithmetic_polynomial_condition G) : number_field_local_bound_10 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, h_le_4336, h7, h_loc_21873, hfin⟩ := valuation_product_condition_2.iterate_growth_bounds_1 hL g (finrank ℚ F) hd
  obtain ⟨hfinite, h_loc_15751⟩ := valuation_product_condition_2.frames_finite_card_le hG hC hP
  let : Fintype (valuation_product_condition_2.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.weight_lt_of_boundary_bound (g + 1); omega
  have h_loc_9729 : Fintype.card (valuation_product_condition_2.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_loc_15751.trans hcard
  obtain ⟨𝒢, h𝒢, h_loc_3471⟩ := hF (G^[2] (g + finrank ℚ F)) P T (valuation_product_condition_2.frames g P T) (fun β => β.1)
    (pair_bound_mono hgg hP) hD h_loc_9729
    (fun β i => quot_of_size_mono hg1 (valuation_product_condition_2.quotient_size_of_algebraic_size hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_loc_8050 : point_complexity_bound (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases h_loc_3471 F z h_le_4336 (fun f hf => h_loc_8050 f (alg_111 h_loc_21873 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptional_mono_1 h_loc_21873 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_loc_19396 : point_complexity_bound (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_loc_8050 f (alg_111 h7 hf)
    have key := valuation_product_condition_2.sum_local_logs_le hPL hG hS hC hP hD z h_loc_19396 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have height_ratio_le : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right height_ratio_le hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition in
private theorem valuation_transfer_of_polynomial_bound (hPL : AbsoluteValueExtensionLaws) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Pol_100.EquivariantRadialContraction G)
    (hC : adapted_basis_valuation_condition G) (hF : GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2 G) : number_field_valuation_condition_13 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, h_loc_21873, hfin⟩ := valuation_product_condition_2.log_factorial_growth_bound hL g (finrank ℚ F)
  obtain ⟨hfinite, h_loc_15751⟩ := valuation_product_condition_2.frames_finite_card_le hG hC hP
  let : Fintype (valuation_product_condition_2.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.weight_lt_of_boundary_bound (g + 1); omega
  have h_loc_9729 : Fintype.card (valuation_product_condition_2.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_loc_15751.trans hcard
  obtain ⟨𝒢, h𝒢, h_loc_3471⟩ := hF (G^[2] (g + 1)) P T (valuation_product_condition_2.frames g P T) (fun β => β.1)
    (pair_bound_mono hgg hP) hD h_loc_9729
    (fun β i => quot_of_size_mono hg1 (valuation_product_condition_2.quotient_size_of_algebraic_size hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_loc_8050 : point_complexity_bound (G' g) (P.x ∘ T) z := hz
  rcases h_loc_3471 F z (fun f hf => h_loc_8050 f (alg_111 h_loc_21873 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptional_mono_1 h_loc_21873 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_loc_19396 : point_complexity_bound (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_loc_8050 f (alg_111 h7 hf)
    have key := valuation_product_condition_2.sum_local_logs_le hPL hG hS hC hP hD z h_loc_19396 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have height_ratio_le : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right height_ratio_le hH
    have h_lt_325 := log_abs_number_field_discr_nonneg_1 F
    have exh_100 : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem valuation_product_condition_holds_2 : valuation_product_condition_2 := fun hPL _ _ hL hS hC =>
  ⟨valuation_transfer_of_finite_bound hPL hL hS hC, valuation_transfer_of_polynomial_bound hPL hL hS hC⟩

end w_arith.MonotoneChainCompleteness
