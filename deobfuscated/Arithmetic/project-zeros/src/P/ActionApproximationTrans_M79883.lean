module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SiegelUniformizationFstOfProd_M67785
public import P.MeanSquareShiftCancel_M41428
public import P.BoundedFiltrationMapNnrealSmul_M20235

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel}

theorem action_approximation_trans {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : Inv_100 w Γ)
    (v₁ : Inv_100 w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ h_loc_230 : ℝ} (h₁ : Le act u (Inv_100.differential_height_data_of_coordinates_2 K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 v) ≤ δ₃)
    (h₄ : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → matrix_family_bilinear_form (u.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - h_loc_230 ≤ matrix_family_bilinear_form (u.Y X) (v.Y X)) :
    Le act u (Inv_100.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * h_loc_230 + 2 * K * δ₃ * FiniteIndexData.specialized_height_data u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := FiniteIndexData.lintegral_le_of_exceptional_set (FiniteIndexData.le_smul h₂ K) h₁
  have hC := FiniteIndexData.projective_image_relation hA K
  have hR := FiniteIndexData.le_of_square_corner_bounds hC (FiniteScaling.differential_height_pairing_zero v₁ K)
  have hL := FiniteIndexData.action_bound_of_square_error hR (FiniteScaling.valuation_bilinear_form_lower_bound u v K h₃ h₄)
  exact FiniteIndexData.family_le_mono hL (le_of_eq (by ring))

end ExtendedRiemannHypothesis_1.Filter
