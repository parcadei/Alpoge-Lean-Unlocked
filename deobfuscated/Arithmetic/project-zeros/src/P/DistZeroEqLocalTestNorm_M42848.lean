module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.BoundedParameterSetAtZero_M54249
public import P.PairingSingletonEqIntegral_M94734
public import P.FinitePolynomialSystemEstimate_M26091
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_zero_eq_local_test_norm (x : w.A.M.F) : dist x 0 = isi_100 x := by
  have h := MetricCone.dist_sq_eq_symm_integral x (0 : w.A.M.F)
  rw [gauge_eq_zero_iff.2 rfl, bilinear_form_zero_right] at h
  have h' : dist x 0 ^ 2 = isi_100 x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (matrix_norm_nonneg _) two_ne_zero).1 h'

theorem siegel_family_change_modulus {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : Inv_100 w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (y.Y X) ≤ M)
    {X : characteristic_locus → ∀ α, ZMod (q' α)} (hX : siegel_uniformization_1 X) : isi_100 ((exists_algebraically_closed_lift 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, h_le_5470⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) hX.1
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A) := uniform_pair_iff.2 ⟨hX, hA, h_le_5470.symm⟩
  have h_loc_22706 : siegel_uniformization_1 (exi_114 A X) := uniform_pair_iff.2 ⟨hA, hX, h_le_5470⟩
  have h_loc_20222 : siegel_uniformization_1 (exi_114 (fun o => combine_residue_families_1 (A o) (X o)) X) :=
    siegel_uniformization_1.finite_polynomial_system_estimate h_loc_22706 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : siegel_uniformization_1 (fun o => combine_residue_families_1 (A o) (X o)) := (uniform_pair_iff.1 h_loc_20222).1
  have h_loc_16477 : filtration_level_condition_bounded_filtration_map X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) = 0 :=
    ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_filtration_map_add_smul w.A.toNormalizedMeasureAction hX.1 hA.1 h_le_5470.symm (mem_polar_cone_of_action_eq_zero (A := w.A) projection_zero) (FiniteMeasureSum_3.bounded_parameter_set_at_zero X) 1
  have wed_100 : (exists_algebraically_closed_lift 1 q' y).Y X =
      filtration_level_condition_bounded_filtration_map X (y.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) := by
    show (push (product_siegel_family_1 1 q' y)).Y X = _
    rw [push_family_apply_1 _ X A h_loc_12507]
    rfl
  have height_bound_scaled_monomial : dist (y.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ≤ dist (y.Y (fun o => combine_residue_families_1 (A o) (X o))) 0 := by
    have h := Ari_102.MetricCone.dist_translate_scaled_sum (y.Y (fun o => combine_residue_families_1 (A o) (X o))) ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((exists_algebraically_closed_lift 1 q' y).Y X) 0 ≤ isi_100 (y.Y (fun o => combine_residue_families_1 (A o) (X o))) := by
    rw [wed_100, ← h_loc_16477]
    refine (SiegelGeneratorStep.dist_filtration_map_le_2 X _ _).trans (height_bound_scaled_monomial.trans (le_of_eq ?_))
    exact dist_zero_eq_local_test_norm _
  rw [← dist_zero_eq_local_test_norm]
  exact hd.trans (hy _ hB)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1
