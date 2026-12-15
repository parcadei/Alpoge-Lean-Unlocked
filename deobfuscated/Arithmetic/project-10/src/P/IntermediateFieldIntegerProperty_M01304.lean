module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation

theorem intermediate_field_integer_property_1 : intermediate_field_polynomial_condition_38 := by
  intro X γ c hκ
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have h_le_6337 : X.κ ≤ L := by
    rw [hκ]
    exact IntermediateField.adjoin.mono _ _ _ (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have h_mem_1944 : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hint : ∀ y : X.K, IsIntegral L y := by
    intro y
    have h1 : IsAlgebraic (Algebra.adjoin X.κ (Set.range X.T)) y := X.basis.isAlgebraic.isAlgebraic y
    have h2 : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y := h1
    have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra := by
      intro z hz
      have hsub : Algebra.adjoin X.κ (Set.range X.T) ≤ (IntermediateField.extendScalars h_le_6337).toSubalgebra :=
        Algebra.adjoin_le (Set.range_subset_iff.2 h_mem_1944)
      exact hsub hz
    have h3 : IsAlgebraic L y := IsAlgebraic.tower_top_of_subalgebra_le hle h2
    exact h3.isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have h_loc_18710 : IntermediateField.restrictScalars ℚ (IntermediateField.adjoin X.κ (S : Set X.K)) = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← h_loc_18710, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 h_le_6337))
  have hfin : FiniteDimensional L (IntermediateField.adjoin L (S : Set X.K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => hint y
  rw [htop] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end w_arith.V.ParametricPolynomialPresentation
