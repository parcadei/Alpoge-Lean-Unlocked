module

public import P.SquareCornerBounds_M08298
public import P.HeightLeOfSumBounds_M10499
public import P.IntegralBoundLeOne_M09622
public import P.DiscreteScaleBounds_M85479

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem family_size_le_radius_add_error {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : isi_100 (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : isi_100 u ≤ R := AverageEstimates.height_le_of_filtration w.A.mass (SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hu) hu.range
  have h2 := prime_power_residue_family_condition.ModularMeasure_8.siz_101 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
