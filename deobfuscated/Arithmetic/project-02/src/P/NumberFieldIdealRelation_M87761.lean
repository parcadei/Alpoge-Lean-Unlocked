import P.IsDedekindOrder_M64888
import P.PowerSeriesMapOfDerivations_M81503

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1 MvPolynomial

open has_rational_specialization in
theorem number_field_ideal_relation_1 : ideal_height_condition_7 := by
  rintro ValuationDegreeRules ⟨c₁, t1, h_loc_667⟩ ⟨c₀, scaled_matrix_product_expansion, hE⟩
  have cartan_sum_bracket_generators : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => exi_112 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, exi_112 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    scaled_matrix_product_expansion.comp (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) cartan_sum_bracket_generators))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, h_loc_1476, hD⟩ := h_loc_667 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_diff, hZc, int_109⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, h_diff, by subst h_loc_1476; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_le_1681, hFE, h_loc_16184, hγ⟩ := hD F hF b hb
  choose b' hb' using h_loc_16184
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have eva_108 : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨polynomial_condition_6, polynomial_compatibility_6⟩, h_loc_5482, h_le_1859, polynomial_support_condition_holds_4⟩ := int_109 E b' h_le_1681 hinj eva_108
  have h_ne_zero_173 : 0 ≤ ht (fun i => up (b' i)) :=
    (ValuationDegreeRules.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (ValuationDegreeRules.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1681) h_ne_zero_173
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v wed_100 p hp hvp => ?_⟩⟩
  · have h_loc_23187 : aeval b' p = 0 := (algebraMap E base_field).injective (by rw [map_zero, ← h0]; exact (aeval_up b' p).symm)
    have := polynomial_condition_6 a p hp h_loc_23187
    have hg : ∀ i, prime_factors_at_chart (fun i => up (b' i)) p i = up (prime_factors_at_chart b' p i) := fun i => aeval_up b' (pderiv i p)
    calc ∑ i, up (u a i) * prime_factors_at_chart (fun i => up (b' i)) p i = ∑ i, up (u a i * prime_factors_at_chart b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * prime_factors_at_chart b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E base_field)
  · rcases polynomial_compatibility_6 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E base_field))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := base_field)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E base_field).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_loc_5482 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_le_1859 (InfinitePlace.mk (σ.comp (algebraMap E base_field))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E base_field)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (arithmetic_function_family_of_intertwining (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E base_field)) (arithmetic_function_family_of_intertwining b' (u a) π)‖ := by rw [transport_intertwining_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := ValuationDegreeRules.restrict E v wed_100 ⟨p, hp.ne_zero, hvp⟩
    have mul_map_div_of_fixed : l (p : E) < 1 := by
      have := (power_series_map_of_derivations ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact valuative_rank_one_bounds_up ht htv b' u p (polynomial_support_condition_holds_4 l p hp mul_map_div_of_fixed)

end w_arith.EffectiveForm_1
