import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem valued_field_condition_holds_1 : padic_proximity_of_siegel_hypotheses := by
  intro tendsto_coeff_sum_smul sp chart_linear_comp_eq_transition en matrix_reduction_of_auxiliary_bounds exi_145 I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents _ _ k₀ F₀ base_field _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := tendsto_coeff_sum_smul.clear I U k₀ φ κ a hφ halg ⊤ _ ((tendsto_coeff_sum_smul.mon k₀ ⊤).prod ℕ (homogeneous_elimination_estimate n₀ n₁) _ fun w _ =>
    (tendsto_coeff_sum_smul.mat k₀ (Fin M) ⊤ _ (fun τ => (derivation_bound_of_polynomial_system Q (e w)).map τ.φ) _ (fun i j => (tendsto_coeff_sum_smul.alg k₀ ⊤).atom _ trivial)
      ((matrix_reduction_of_auxiliary_bounds k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, exi_145 _ _ k₀ F₀ base_field _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, eventually_place_range_eq sp hl hσ hX hQ,
    eventually_place_values_eq hσ hX Q, (eventually_all_finset (homogeneous_elimination_estimate n₀ n₁)).mpr fun w _ => map_derivation_bound hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h1 F hF
  refine ⟨m, m1, dot_product_singleton_words, fun v wed_100 hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have exists_uniform_valuation_bound_of_is_algebraic (w : ℕ) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) := chart_linear_comp_eq_transition base_field (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := elimination_weight_bounds hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.exists_integral_tuple_of_valuation_bound.1.mono (elimination_weight_bounds hf.low.2.1 hf.low.2.2 hw).2) h3 (Dua_100.pow_mul_mem_of_span_mul_le (h2.basis w hw).1)
  simp only [h4] at exists_uniform_valuation_bound_of_is_algebraic
  have pos (w : ℕ) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((exists_uniform_valuation_bound_of_is_algebraic w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) :=
    ((tendsto_coeff_sum_smul.exists_complementary_rank_minor base_field (Fin M) _ ((derivation_bound_of_polynomial_system Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : valuation_scale v ((derivation_bound_of_polynomial_system Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (ad_cube_apply_eq_ad_apply v wed_100)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := exists_uniform_valuation_bound_of_is_algebraic w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (tendsto_coeff_sum_smul.local_derivation_defect base_field (Fin M) _ v _ _ wed_100 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 wed_100 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end w_arith.ValuedFieldExtensions_5.Data_1
