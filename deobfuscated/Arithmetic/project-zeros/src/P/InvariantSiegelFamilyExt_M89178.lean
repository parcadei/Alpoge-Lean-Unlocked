module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.MeanSquareShiftCancel_M41428

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem invariant_siegel_family_ext_1 {y y' : Inv_100 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem valuation_sub_mul_lt_of_close {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : FiniteIndexData.SquareCornerBounds y y' e) (h' : FiniteIndexData.SquareCornerBounds y' y'' e') :
    FiniteIndexData.SquareCornerBounds y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem square_corner_bounds_mono_1 {y y' : Inv_100 w Γ} {e e' : ℝ} (h : FiniteIndexData.SquareCornerBounds y y' e) (he : e ≤ e') : FiniteIndexData.SquareCornerBounds y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem corner_map_smul (c ρ : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) :
    Inv_100.smul c (FiniteIndexData.square_corner_bounds_map ρ φ y) = FiniteIndexData.square_corner_bounds_map (c * ρ) φ (Inv_100.smul c y) := by
  apply invariant_siegel_family_ext_1
  funext X
  show c • (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)
  rw [MetricCone.smul_metric_cone_box, smul_smul]

theorem corner_bounds_map_add (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : Inv_100 w Γ) :
    FiniteIndexData.square_corner_bounds_map ρ φ (FiniteIndexData.square_corner_bounds_map ρ' φ y) = FiniteIndexData.square_corner_bounds_map (ρ' + ρ) φ y := by
  apply invariant_siegel_family_ext_1
  funext X
  exact Ari_102.PrimeLocalAnalysis.add_smul_add_smul_same _ _ _ _

theorem square_corner_map_id (ρ : ℝ≥0) (u : Inv_100 w Γ) : FiniteIndexData.square_corner_bounds_map ρ id u = FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ρ) u := by
  apply invariant_siegel_family_ext_1
  funext X
  exact MetricCone.binary_sum_comm _ _

theorem corner_map_base_value (ρ : ℝ≥0) : (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w Γ) = FiniteIndexData.square_corner_bounds_map ρ id FiniteIndexData.exists_bounded_local_ideal_expansion := by
  apply invariant_siegel_family_ext_1
  funext X
  exact (MetricCone.zero_box_add_1 _).symm

theorem add_smul_add_smul (P Q : Inv_100 w Γ) (a b : ℝ≥0) :
    FiniteIndexData.add (FiniteIndexData.add P (Inv_100.smul a Q)) (Inv_100.smul b Q) = FiniteIndexData.add P (Inv_100.smul (a + b) Q) := by
  apply invariant_siegel_family_ext_1
  funext X
  exact Ari_102.PrimeLocalAnalysis.add_smul_add_smul_same _ _ _ _

theorem corner_map_shift_bound (θ ρ : ℝ≥0) (hθ : 0 < θ) (h_lt_3 : θ ≤ ρ) (y : Inv_100 w Γ) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image θ (FiniteIndexData.square_corner_bounds_map ρ id y)) (FiniteIndexData.square_corner_bounds_map (ρ - θ) id y) 0 := by
  set Z := FiniteIndexData.square_corner_bounds_map (ρ - θ) id y with int_109
  have hY : ∀ X, (Inv_100.smul θ (Inv_100.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : FiniteIndexData.square_corner_bounds_map ρ id y = FiniteIndexData.add (Inv_100.smul θ (Inv_100.smul θ⁻¹ Z)) (Inv_100.differential_height_data_of_coordinates_2 θ) := by
    apply invariant_siegel_family_ext_1
    funext X
    show _ = (Inv_100.smul θ (Inv_100.smul θ⁻¹ Z)).Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
    rw [hY X]
    show y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (X o))) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (X o))
    rw [Ari_102.PrimeLocalAnalysis.add_smul_add_smul_same, tsub_add_cancel_of_le h_lt_3]
  have key := ExtendedRiemannHypothesis_1.Filter.FiniteScaling.differential_height_pairing_zero (Inv_100.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1
