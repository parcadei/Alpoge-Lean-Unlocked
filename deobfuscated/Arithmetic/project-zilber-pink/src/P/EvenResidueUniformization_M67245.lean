module
public import P.ThetaResidueMeasureData_M54921
public import P.LocusWeightProjection_M40264

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem even_residue_uniformization (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (hw : pri_102) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e S k i₀ n om) {I₀ : Finset prime_measure_index} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (hU : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136))
    {V : Fin 2 → characteristic_locus → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set prime_measure_index)) {τ₀ : ℝ} (exists_uniform_witt_lifts : prime_power_residue_condition_1 τ₀ ![h_arg_9710, h_arg_7136] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → characteristic_locus → ℤ} {η δ ζ ρ : ℝ} (hL : ResidueBasisLifts W n h_arg_9710 h_arg_7136 I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (h_le_5388 : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (prime_measure_eq_1 : 0 ≤ ζ) (prime_measure_eq_4 : 3 ≤ k) (prime_condition_of_integral_matrix : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (parameter_pos_1 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (prime_measure_bound_7 : δ ^ 2 / 4 + 2 * η + LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (prime_bound_le : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 I₀) I)],
      Nonempty (ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ (Lift.finite_coordinate_stabilizer (fin_110 I₀) I) N' ν a a' sl Lv
        (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_loc_1054 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_loc_16186 := prime_power_residue_error_bound OrthogonalMatrixSplitting hV exists_uniform_witt_lifts hτ h_loc_1054
  have hHN : theta_measure_condition OrthogonalMatrixSplitting n I₀ ![h_arg_9710, h_arg_7136] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_loc_16186 a c ha hc ha' hc' v).mono parameter_pos_1
  have h_le_1264 : (com_125.Field.Quantitative_1.GeneralPosition_1.projective_residue_set N').card = k := by
    classical
    unfold com_125.Field.Quantitative_1.GeneralPosition_1.projective_residue_set
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have h_le_3772 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := uniform_projective_subset_estimate (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) hw h hU (N' := com_125.Field.Quantitative_1.GeneralPosition_1.projective_residue_set N') (by omega) h_le_3772 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((com_125.Field.Quantitative_1.GeneralPosition_1.projective_residue_set N').card : ℝ)⁻¹ + 1 / k) = LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k := by
    rw [h_le_1264]
    simp [LogarithmicScaleBounds_1.sqrt_scaled_product_le_one, one_div]
  rw [eT] at T
  have prime_measure_eq_3 : 1 / (k : ℝ) ≤ LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 matrix_comparison_of_local_data.le
    simp only [LogarithmicScaleBounds_1.sqrt_scaled_product_le_one, one_div]
    nlinarith
  have exi_115 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroup_average (Lift.finite_coordinate_stabilizer (fin_110 I₀) I)
        (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀))
        (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n)
          (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_filtration_dist_le_1 (FiniteMeasureModels.loc_finite_coordinate_projection _) _ (by positivity)
  filter_upwards [exi_115] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      eventually_norm_sub_fderiv_le_second_variable := hU
      T := T
      prime_measure_eq_3 := prime_measure_eq_3
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      measure_upper_bound := h_le_5388
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      prime_measure_eq_4 := prime_measure_eq_4
      prime_condition_of_integral_matrix := prime_condition_of_integral_matrix
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      parameter_pos_1 := by positivity
      prime_measure_bound_7 := prime_measure_bound_7
      hδ1 := hδ1
      prime_bound_le := prime_bound_le.le
      parameter_le := h_le_3772.le
      prime_measure_eq_1 := prime_measure_eq_1 }

end com_125.Field.Quantitative_1.GeneralPosition_1
