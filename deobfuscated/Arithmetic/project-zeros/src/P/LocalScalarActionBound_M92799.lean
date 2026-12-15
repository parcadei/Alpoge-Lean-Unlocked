module

public import P.FieldRangeLeOfRatiosGenerate_M06834
import P.ResidueWeightEqSucc_M71103
import P.LocalizedIndicatorWeightSubEq_M07097
import P.EstimateAddLimitLeTranslate_M74262

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem local_scalar_action_bound {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.monodromy_comparison_condition = (1 - 1 / (k : ℝ)) * ∑ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) -
      (1 - 1 / (2 * k : ℝ)) * isi_100 ((F.E.exi_107.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ^ 2 + 1 / 2 * ∑ v, isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have h_loc_4634 : (F.E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * F.local_pair_relation := by
    have h : F.E.arithmetic_compatibility_of_three_comparisons = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.r_eq_of_denominator_ne_zero]
  have h_cont_63 : ∀ v, (F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average :=
    fun v => F.E.projection_weight_eq_sum_1 (by simp)
  have hmp : (F.E.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average := F.E.projection_weight_eq_sum_1 hp
  have h_loc_6445 : ∀ (x : A.M.F) (c : ℝ),
      isi_100 (x.represents_ultralimit_scalar_action c) ^ 2 = isi_100 x ^ 2 + 2 * c * x.mul_volume_ball_le_lintegral_of_circle_average + c ^ 2 * Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) := by
    intro x c
    rw [← pairing_self_eq_norm_sq, Mri_100.pairing_translate_left, Mri_100.pairing_translate_right, Mri_100.first_moment_translate, pairing_self_eq_norm_sq]
    ring
  have h_loc_12061 : F.E.exi_107.polynomial_measure_constant F.E.exi_107 = isi_100 (F.E.exi_107.exi_113 p) ^ 2 := weighted_atlas_transform.FixedPairDecomposition.invariant_eq_square _ hp
  have h1 : ∑ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) =
      ∑ v, matrix_family_bilinear_form (F.E.z v) (F.E.exi_107.exi_113 ((F.node v : ℚ), 1)) + (F.E.arithmetic_compatibility_of_three_comparisons : ℝ) * ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average +
        k * (F.local_pair_relation * (∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average + F.E.arithmetic_compatibility_of_three_comparisons * Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit))) := by
    simp only [bounded_complexity_polynomial_locus, Mri_100.pairing_translate_left, Mri_100.pairing_translate_right, Mri_100.first_moment_translate, h_cont_63,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 = ∑ v, isi_100 (F.E.z v) ^ 2 + 2 * F.local_pair_relation * ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average +
      k * ((F.local_pair_relation : ℝ) ^ 2 * Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit)) := by
    simp only [bounded_complexity_polynomial_locus, h_loc_6445, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h_loc_6445 (F.E.exi_107.exi_113 p) F.E.arithmetic_compatibility_of_three_comparisons
  rw [hmp] at h3
  rw [h1, h2, h3, monodromy_comparison_condition, h_loc_12061, h_loc_4634]
  field_simp
  ring

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
