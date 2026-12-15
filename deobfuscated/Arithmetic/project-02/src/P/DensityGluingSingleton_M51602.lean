import P.CommonValuationCriteria_M26430

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.IndependentColumns

open scoped NNReal

theorem density_gluing_singleton {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    compact_chart_density_gluing Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold compact_chart_density_gluing
  simp only [hc, ciInf_const]

end w_arith.IntermediateFieldIndependence_2.IndependentColumns

namespace w_arith.IntermediateFieldIndependence_2

open IndependentColumns

theorem matrix_valuation_property_4 : common_valuation_reduction_condition := by
  intro _ _ hSub h_arg_1597 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW wed_100 height_cons_one_le_sum
  have hlo_136 : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have h_loc_17868 : is_bounded_subspace ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 wed_100)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 height_cons_one_le_sum
  obtain ⟨hs, exists_weighted_homogeneous_monic_relation, -, -⟩ := h_arg_1597 L Ω t hb V V' V'' ν 1 ![v] (hlo_136 ▸ h_loc_17868) hli
  simp only [density_gluing_singleton] at hs exists_weighted_homogeneous_monic_relation
  exact ⟨hs, hlo_136 ▸ exists_weighted_homogeneous_monic_relation⟩

end w_arith.IntermediateFieldIndependence_2
