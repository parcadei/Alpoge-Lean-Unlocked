module

public import P.SquareCornerBounds_M08298
public import P.NormLeOfRational_M16826

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem height_le_radius_add_error {y : Inv_100 w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : cartier_image_condition y R D o) :
    specialized_height_data y ≤ R + o := by
  classical
  by_cases hX : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X
  · obtain ⟨X, h_loc_20584⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X h_loc_20584
    have hn : isi_100 y' ≤ R := norm_le_of_rational w hR hy'
    have ht : isi_100 (y.Y X) ≤ dist (y.Y X) y' + isi_100 y' := dist_triangle _ _ _
    rw [siegel_value_eq_of_uniformization y X h_loc_20584]
    rw [dist_comm] at hd
    linarith
  · have h0 : specialized_height_data y = 0 := by
      unfold specialized_height_data
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeAverage
