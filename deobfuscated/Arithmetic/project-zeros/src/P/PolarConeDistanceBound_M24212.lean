module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.EquivariantPrimeFamilyBound_M93714
public import P.ExistsUniformWeightPowerBound_M00188
public import P.DistNormalizeLeOfZero_M88122
public import P.BinarySumComm_M19347

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

theorem polar_cone_distance_bound (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {y z h_arg_8944 h_arg_11851 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : mem_polar_cone_1 (h_arg_8944 ⊞₂ h_arg_11851))
    (hd₁ : dist y h_arg_8944 ≤ ε₁) (hd₂ : dist z h_arg_11851 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.extension_set_of_finset * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.extension_set_of_finset * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      isi_100 (exi_148 u) ≤ δ ∧ dist u (h_arg_8944 ⊞₂ h_arg_11851) ≤ 4 * (w.extension_set_of_finset + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral w.toExt
  have hlo_118 : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with h_loc_18331
  have h_lt_205 : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one h_lt_205]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with h_arg_12545
  have h_le_1258 : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [h_le_1258]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, h_le_1258, ← h_loc_18331]; field_simp
  have hB₁ : 0 ≤ B₁ := (com_125.Field.Ext.lie_word_height_nonneg w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (com_125.Field.Ext.lie_word_height_nonneg w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [h_le_1258, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := MetricCone.measure_lower_bound c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.exists_uniform_weight_power_bound hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have h_lt_573 : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := MetricCone.measure_lower_bound c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.exists_uniform_weight_power_bound hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← h_loc_18331]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have h_loc_21856 : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have h_loc_19822 : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    com_125.Field.MaskedCoefficientBounds.exists_close_prime_approximation w.toMaskedCoefficientBounds w.radial_contraction.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with h_arg_1444
  have h_loc_12911 : |y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
    have e := Ari_102.Mri_100.abs_sub_le_dist_of_normalized hm y' (c • y)
    rw [Ari_102.Mri_100.residue_weight_eq_succ, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have h_le_8158 : |z'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
    have e := Ari_102.Mri_100.abs_sub_le_dist_of_normalized hm z' (c • z)
    rw [Ari_102.Mri_100.residue_weight_eq_succ, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have h_le_8669 : |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * δ := by
    rw [h_arg_1444, Ari_102.Mri_100.filtration_sum_projection]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := com_125.Field.Ext.IsRat.exists_maximal_ideal_of_valuation h3 h4
  have h_loc_13642 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.exists_maximal_ideal_of_valuation (R + 1) (B₁ + B₂ + w.extension_set_of_finset * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have h_le_566 : dist x.exists_maximal_ideal_of_valuation x ≤ 4 * δ := by
    have e := Ari_102.Mri_100.dist_sq_eq_base_add_coord_sq hm x.exists_maximal_ideal_of_valuation x
    rw [Ari_102.Mri_100.valuation_projection_idem hm, dist_self, Ari_102.Mri_100.filtration_invariant_eq_zero hm] at e
    have hsq : dist x.exists_maximal_ideal_of_valuation x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp h_le_8669
      nlinarith
    nlinarith [dist_nonneg (x := x.exists_maximal_ideal_of_valuation) (y := x)]
  have hdx : dist x (h_arg_8944 ⊞₂ h_arg_11851) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := Ari_102.MetricCone.ContinuousWeights.dist_translate_scaled_sum y' z' h_arg_8944 h_arg_11851
    have t1 := dist_triangle y' (c • y) h_arg_8944
    have t2 := dist_triangle (c • y) y h_arg_8944
    have matrix_submodule_bound_combined := dist_triangle z' (c • z) h_arg_11851
    have integral_base_of_positive_level := dist_triangle (c • z) z h_arg_11851
    linarith
  have hε' : dist x.exists_maximal_ideal_of_valuation (h_arg_8944 ⊞₂ h_arg_11851) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, h_mem_55, hud, height_linear_forms_le⟩ :=
    com_125.Field.Quantitative_1.GaloisSubobjectMeasure.extension_log_error_le w hN ⟨x.exists_maximal_ideal_of_valuation, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, h_mem_55.mono le_rfl (le_of_eq (by ring)), height_linear_forms_le, hud.trans ?_⟩
  have extension_size_le : (1 : ℝ) ≤ w.extension_set_of_finset + 1 := by linarith [w.radial_contraction.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right extension_size_le (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
