module

public import P.IntegralLieMatrixRealization_M45919
public import P.CompactChartDensityGluing_M52287

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.IntegrableBounds

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform MetricCone

theorem step_increment_le_sq {A : DenseRationalPlaceSystem} {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    Fin_101.eta_100 (z.step 1) + 1 - Fin_101.eta_100 (z.step 0) ≤ isi_100 z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have com_102 : ∀ S : A.M.Sub Unit, Ari_102.val S = Fin_101.eta_100 S := fun S => Fin_101.val_eq_ratio_multiplier S
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := by
    rw [Ari_102.paired_integrals_eq_diagonal, com_102, MatrixMeasures.rank_top_eq_card A Unit]
    simp
  have h1 : Fin_101.eta_100 (z.step 1) = z.exists_computable_theta_level.real (Set.Ici 1) := by
    rw [Mri_100.measure_ici_eq_step, com_102]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - Fin_101.eta_100 (z.step 0) = z.exists_computable_theta_level.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [Mri_100.measure_below_eq_total_sub_step, h_loc_18941, hc (-1 + ε), hce, Int.cast_zero, com_102]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.exists_computable_theta_level := (Mri_100.mem_lp_two_id z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.exists_computable_theta_level.real (Set.Ici 1) + (1 - ε) ^ 2 * z.exists_computable_theta_level.real (Set.Iio (-1 + ε)) ≤ isi_100 z ^ 2 := by
    intro ε hε hε'
    rw [Mri_100.norm_sq_eq_integral_sq]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.exists_computable_theta_level :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.exists_computable_theta_level :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - Fin_101.eta_100 (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - Fin_101.eta_100 (z.step 0) with h_arg_4920
  by_contra hlt
  push Not at hlt
  set δ := z.exists_computable_theta_level.real (Set.Ici 1) + B - isi_100 z ^ 2 with hδ
  have prime_bound_le : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with h_arg_3884
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos prime_bound_le (by linarith))
  have congruent_one_pow : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_le_7505 : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← h_arg_3884] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 congruent_one_pow
  rw [← h0 ε hε0 congruent_one_pow] at hk
  have h_loc_14590 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.IntegrableBounds
