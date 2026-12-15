import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem approx (hC : Bou_101) {L : Type} [Field L] (S : FiniteFieldFamily L) (Z : Finset S.monodromy_comparison_condition) (h : ∀ β : S.monodromy_comparison_condition, S.K β.1)
    (n : S.monodromy_comparison_condition → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.finrank_le_sum_local_contributions (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.weak_approximation L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.monodromy_comparison_condition)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem regular_and_value_of_sub_order (hC : Bou_101) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (P : Place_1 k K)
    {a : K} {c : k} (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap k K c)) : P.finrank_le_sum_local_contributions 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.to_add_valuation_1 _ _ P 0 _ _ (P.place_order_antitone zero_le_one h) (P.constant_regular_at_place hC.field_algebra_condition c),
    P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h⟩

theorem valuation_restriction_condition_holds_6 : dedekind_height_of_bounded_interpolation := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.has_100
  let c : S.monodromy_comparison_condition → L := fun δ => if δ = γ ∨ δ = S.adj_100 γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.filtration_data_of_injective_cast ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => regular_and_value_of_sub_order hC _ (hy δ h)
  have disjoint_average_norm_dist_bounds : ∀ δ, M.disjoint_average_norm_dist_bounds (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, inv_one, one_smul, hM.toCompatibleValuationReductions.pow_succ_le_sup]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.adjoint_mem_iff.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.adjoint_relation_injective_1.eq_iff, S.adjoint_involutive.eq_iff, or_comm, @eq_comm _ δ (S.adj_100 γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.filtration_data_of_injective_cast
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.pointwise_refl_eq_1])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
