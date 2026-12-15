import P.ValuationRestrictionConditionHolds_M47433
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem valuation_sum_estimate : extended_place_condition := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  have def_101 := S.other β (S.mem_moved_set_iff_1.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.filtration_data_of_injective_cast (fun δ => δ.2.exists_bounded_homogeneous_reduction) fun _ => 2
    have mixed_anticommutator_eq_scaled_delta : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.valuation_pow_degree_le_of_total_degree_le (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.rec_101 hC.algebraic_extension_condition_3
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.exists_bounded_homogeneous_reduction (y δ.1), δ.2.order_add_of_order_lt_1 hC (δ.2.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.adj_100 β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.2.finrank_le_sum_local_contributions 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => regular_and_value_of_sub_order hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (mixed_anticommutator_eq_scaled_delta δ hδ).ge])
    have disjoint_average_norm_dist_bounds : ∀ δ, M.disjoint_average_norm_dist_bounds (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, inv_one, one_smul, hV.pow_succ_le_sup]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.adj_100 β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.mem_moved_set_iff_1.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [disjoint_average_norm_dist_bounds, δ.2.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]]
        norm_num)
      (fun δ hδ => by
        rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.adjoint_mem_iff.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have le_one_sub_inv_mul : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg def_101.symm, mixed_anticommutator_eq_scaled_delta β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.valuation_eq_one_iff_red_ne_zero (a1 _).1).mpr fun h => ?_, le_one_sub_inv_mul⟩
    · by_cases hγ : γ ∈ S.filtration_data_of_injective_cast
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, Place_1.valuation_eq_exp_neg_order] at le_one_sub_inv_mul
      exact zero_ne_one le_one_sub_inv_mul
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.adj_100 β).1 g = b.1 r := by
    intro r tendsto_inv_pow_at_top_zero r1
    obtain ⟨-, -, x1, deformed_anticommutator⟩ := K.coord L Ω F t hB X b S M hM β
    have cubic_parameter_bound := (ratio_multiplier_pos_iff ((map_ne_zero (M.v (S.adj_100 β).1)).mpr fun h => by simp [h] at x1)).mp (deformed_anticommutator hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr tendsto_inv_pow_at_top_zero)) cubic_parameter_bound
    have com_109 : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.local_implicit_function_estimate r (Nat.pos_of_ne_zero com_109)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff com_109).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.adj_100 β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.valuation_smul, g1, mul_one], by rw [hV.valuation_smul, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
