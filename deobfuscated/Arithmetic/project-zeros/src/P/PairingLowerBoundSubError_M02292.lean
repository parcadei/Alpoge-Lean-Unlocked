module

public import P.ResidueErrorProjectionEq_M58109
public import P.AffineChartOfStalkCondition_M63740
public import P.SkewPairingOfTendsto_M68487
public import P.LocalizedIndicatorWeightSubEq_M25643
public import P.FinsumOverFiberEqBaseAddIte_M06227

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_lower_bound_sub_error (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (F.u ⊞₂ ArithmeticDistribution.weight_sequence_function F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := ArithmeticMeasure_7.affine_chart_of_stalk_condition hH
  obtain ⟨exists_bounded_integer_kernel_generators, cr, hr⟩ := rare_residue_pairing_bound (L := L) κ (k + 1)
  obtain ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, co, ho⟩ := ArithmeticMeasure_7.ske_100 hH (exists_bounded_integer_kernel_generators + 1)
  obtain ⟨cp, hp⟩ := ArithmeticMeasure_7.localized_indicator_weight_sub_eq hH (exists_bounded_integer_kernel_generators + 1)
  obtain ⟨cl, hl⟩ := ArithmeticMeasure_7.finsum_over_fiber_eq_base_add_ite hH (k + 1)
  refine ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, h_loc_7254, hu0, h_loc_23147, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.beta_condition
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have h_loc_5685 : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one h_diff]; linarith
  have h2 : 2 * (E.Z ^ (exists_bounded_integer_kernel_generators + 1))⁻¹ ≤ (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff.le _)
    calc 2 * (E.Z ^ (exists_bounded_integer_kernel_generators + 1))⁻¹ = (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_loc_5685 hi
      _ = (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ := mul_one _
  have h_loc_20176 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (ArithmeticMeasure_7.u₀ F)) (E.S.dist_le_of_rare_residue_error (ArithmeticMeasure_7.coordinate_image F)) - matrix_family_bilinear_form (ArithmeticMeasure_7.u₀ F) (ArithmeticMeasure_7.coordinate_image F) ≤
      (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ := by linarith
  have h_mem_2089 := hr E (hE.mono (by omega)) F.B (ArithmeticMeasure_7.u₀ F) (ArithmeticMeasure_7.coordinate_image F) hy0 hu0 hw0 h_loc_7254 h_loc_23147 hwn h_loc_20176
  rw [ArithmeticMeasure_7.smul_coordinate_image, ← ArithmeticMeasure_7.mul_vec_eq_derivative_sum] at h_mem_2089
  have hlo_101 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg h_diff.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_loc_5685 hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
