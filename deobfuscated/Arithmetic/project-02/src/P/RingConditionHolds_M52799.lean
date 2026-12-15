import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem ring_condition_holds_2 : lang_silverman_bound_of_witt_and_ideal_data := by
  intro K hN h_loc_23339 hH hT h_le_3895 L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), S.n = n → LocalSectionSlopeCondition b.1 M →
      ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b.1 M' ∧ S'.valuative_submodule_condition ∧ ∀ j, SmallRangeSequence L b.1 j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b.1 M' ∧ S'.n < S.n ∧
        ∀ j, SmallRangeSequence L b.1 j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j) →
        ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b.1 M' ∧ S'.valuative_submodule_condition ∧ ∀ j, SmallRangeSequence L b.1 j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, abv_100⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => abv_100 j hj (h3 j hj h)⟩
    by_cases hS : S.degree_nonneg_and_genus_zero_of_degree_zero
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.filtration_data_of_injective_cast, S.d β.1 = 0 ∧ S.d (S.adj_100 β).1 = 0
    · exact step (h_le_3895 L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := h_loc_23339 L Ω F S S' M M' e E new hE R
    have map_aeval_eq_aeval_map_of_compatible : S'.degree_nonneg_and_genus_zero_of_degree_zero := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.prime_matrix_condition_of_siegel_geometry]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.scaled_box_comparison β hβ).2.1⟩
    have padic_complex_valuation_partial_deriv : ∀ β ∈ S.filtration_data_of_injective_cast, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.adj_100 (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.adj_100 β ∈ E
      · have := (R.cut _ h2).2
        rw [S.pointwise_refl_eq_1] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨map_aeval_eq_aeval_map_of_compatible, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (map_aeval_eq_aeval_map_of_compatible _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.exists_theta_mem_mul_with_smul_identity β' i hi.symm
      exact padic_complex_valuation_partial_deriv β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.pointwise_refl_eq_1]
      · exact iff_not_comm.mp (padic_complex_valuation_partial_deriv β (hE β hβ).1)
      · exact iff_not_comm.mp (padic_complex_valuation_partial_deriv _ (S.adjoint_mem_iff.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.map_aeval_eq_aeval_map_of_compatible γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
