import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem real_polynomial_valuation_estimate : polynomial_approximation_condition_8 := by
  intro hC hD h_loc_15843 hK h_loc_2606 k F _ _ _ _ X hg Q Δ hΔ
  have h_loc_7099 : ∀ P' : Place_1 Q.Φ Q.G, ∀ a a' A, Q.FiniteScaleHypotheses a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : Place_1 Q.Φ Q.G, Q.four_term_relation P' → ∀ a a' A, Q.FiniteScaleHypotheses a a' A →
      P'.finrank_le_sum_local_contributions 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.finrank_le_sum_local_contributions n g → P'.finrank_le_sum_local_contributions n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [h_loc_7099 Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.sub_residue_mem_next hC.field_extension_condition_31 (hΔ.1 _)
  · intro P' hm eva_108
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have h_loc_9351 : Q.i ≠ θ := by
      intro h
      apply eva_108
      have hP : Q.residue_action_compatible P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (h_loc_2606 k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := h_loc_15843 k F X Q.Φ Q.i θ Q.is_algebraic_of_is_integral_adjoin h_loc_9351
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.finrank_le_sum_local_contributions 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.sub_residue_mem_next hC.field_extension_condition_31 (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.sub_residue_mem_next hC.field_extension_condition_31 (hm (a f))
      have h3 := P'.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.constant_eq_zero_of_vanishing hC.field_algebra_condition h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have h_loc_18191 : P'.finrank_le_sum_local_contributions 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [h_loc_7099 P' a a' A hB]
      simpa using P'.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (hm _) (P'.constant_regular_at_place hC.field_algebra_condition _)
    have h_ne_zero_207 : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have h_loc_11950 : P'.valuation_pow_degree_le_of_total_degree_le (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.filtration_iff_le_valuation h_ne_zero_207).1 h_loc_18191
      have h1 : ¬ 1 ≤ P'.valuation_pow_degree_le_of_total_degree_le (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 h_ne_zero_207 h_loc_11950 f hf

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
