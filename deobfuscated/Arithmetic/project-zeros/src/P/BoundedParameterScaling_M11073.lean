module

public import P.SquareCornerBounds_M08298
public import P.CoreHypotheses_M23456
public import P.FinitePolynomialSystemEstimate_M26091
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.ThetaCompatibilityOfEvenLevel_M09226

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteWeightChoice

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem bounded_parameter_scaling {Γ : Type} [Fintype Γ] (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : weighted_atlas_transform.CoreHypotheses w.A.M, c.z = weighted_atlas_transform.filtration_eq_self_of_bounded R₀ (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ∧
      ∀ y : w.A.M.F, bou_100 X y → ∀ R : ℕ, Mri_100.weighted_witt_matrix_condition c.z c.z' (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) := by
  obtain ⟨B, hB⟩ := siegel_uniformization_1.exists_filtered_generators hX
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (B.exi_106 w.A.toNormalizedMeasureAction) := by
    have := FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B
    rwa [hB.top] at this
  have h_loc_3363 : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, h_le_267⟩ := weighted_atlas_transform.exists_cell_measure_of_steps h_loc_8599 h_loc_3363 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, Mri_100.scalar_action_zero]
  · intro y hy R
    have hlo_123 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (B.exi_106 w.A.toNormalizedMeasureAction) y := by
      have := FilteredNilpotentGenerators.weighted_condition_of_power_series (W := w.A.toNormalizedMeasureAction) (bou_100.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : Mri_100.weighted_witt_matrix_condition c.z c.z' y := fun a => h_le_267 _ (hlo_123 a)
    have h_loc_18247 : Mri_100.weighted_witt_matrix_condition c.z c.z' (t • y) := c.adj_100.weighted_matrix_condition_smul_2 hyc t
    have hst : MeasureWeights.filtration_relation (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y)) (t • y) := by
      intro a
      simp only [weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.the_104 c.adj_100 h_loc_18247

end ExtendedRiemannHypothesis_1.FiniteWeightChoice
