module
public import P.GaloisCoordinateApply_M07334
public import P.TraceBoundObservableOfProjection_M48425
public import P.ThetaResidueMeasureData_M54921
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.EventualResidueModelMove_M10682

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.NumberFieldVolumes
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

theorem log_scale_product_le (w : FlatUltrafilterModel L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.integral_size_bound Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold FlatUltrafilterModel.integral_size_bound
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.integral_size_bound Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.integral_size_bound Y N') with h0 | hpos
    · have h_loc_23187 : (Y : ℝ) * w.integral_size_bound Y N' = 0 := by exact_mod_cast h0
      rw [h_loc_23187, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem two_le_integral_size_bound (w : FlatUltrafilterModel L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.integral_size_bound Y N' := by
  unfold FlatUltrafilterModel.integral_size_bound
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.basis_card_pos).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem integral_coordinate_sqrt_log_bound (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    isi_100 (w.W.F (configuration_space.F (Setoid.ker (T.galois_integral_coordinate β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have exists_det_difference_representation : Setoid.ker (T.galois_integral_coordinate β N' l) = Setoid.ker (T.Ari_100 β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((ring_of_integers_encoding L).injective.eq_iff).symm
  rw [exists_det_difference_representation]
  show isi_100 (witt_lift_matrix_condition w.W (T.Ari_100 β N' l)) ≤ _
  exact (T.arithmetic_family_norm_le w.W β hY hN l).trans (Real.sqrt_le_sqrt (log_scale_product_le w hY hN))

theorem moved_scale_sqrt_log_bound (w : FlatUltrafilterModel L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : residue_coordinate_space) :
    isi_100 (w.W.F (((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := integer_residue_log_bound w.W hY (two_le_integral_size_bound w hY hN)
  have hp : (((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).move g.1).EventualResidueModel :=
    com_125.PrimePlaceMeasure_2.eventual_residue_model_move Y (w.integral_size_bound Y N') hθ g
  have hs : ((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).EventualResidueModel :=
    eventual_residue_model_closure.scale (eventual_residue_model_top _) (by exact_mod_cast hθ)
  rw [(NormalizedMeasureAction.eventual_residue_invariants _ hp).2, hs.norm_move g.2, (eventual_residue_model_top _).norm_scale_1 (by exact_mod_cast hθ),
    ← (NormalizedMeasureAction.eventual_residue_invariants w.W (eventual_residue_model_top _)).2]
  have h0 : 0 ≤ isi_100 (w.W.F (configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N'))) := dist_nonneg
  calc (θ : ℝ) * isi_100 (w.W.F (configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')))
      ≤ 1 * isi_100 (w.W.F (configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = isi_100 (finite_coordinate_element w.W (w.prime_index_window_1 Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (log_scale_product_le w hY hN)

end com_125.Field.Quantitative_1.NumberFieldVolumes
