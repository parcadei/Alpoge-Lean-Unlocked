module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem log_place_weight_nonneg (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem abs_pairing_sub_le_dist_mul_dist (p : PadicComplexValuation L) (u u' : h.W.M.F) {n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X} (hn : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0) :
    |(h.exists_alg_closed_valuation_extension p).b u n - (h.exists_alg_closed_valuation_extension p).b u' n| ≤ dist u u' * dist n ProjectiveKobayashiChain.o := by
  have key := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties u u').2.2.2.2 n ProjectiveKobayashiChain.o hn (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero
  simp only [(h.exists_alg_closed_valuation_extension p).base_value_eq_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero (h.exists_alg_closed_valuation_extension p).pairing_singleton_eq_integral u u') dist_nonneg)

theorem polynomial_sum_lipschitz (ν : h.LocalDivisorSpaces) (u u' : h.W.M.F) :
    |polynomial_sum_bound ν u - polynomial_sum_bound ν u'| ≤ dist u u' * h.local_divisor_measure ν := by
  unfold polynomial_sum_bound MaskedCoefficientBounds.local_divisor_measure
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := log_place_weight_nonneg h p
  calc |h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u (ν.n p) - h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b u' (ν.n p)|
      = h.log_place_weight p * |(h.exists_alg_closed_valuation_extension p).b u (ν.n p) - (h.exists_alg_closed_valuation_extension p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.log_place_weight p * (dist u u' * dist (ν.n p) ProjectiveKobayashiChain.o) :=
        mul_le_mul_of_nonneg_left (abs_pairing_sub_le_dist_mul_dist h p u u' (ν.compact_chart_density_gluing p)) hw
    _ = dist u u' * (h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by ring

theorem local_divisor_weight_nonneg (ν : h.LocalDivisorSpaces) : 0 ≤ h.local_divisor_measure ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_place_weight_nonneg h p) dist_nonneg

theorem local_masked_estimate {Γ Δ : Type} {W₀ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hW : Loc W₀) (int_109 : Loc Z)
    (matrix_field_condition : Indep W₀ Z) {S t : h.W.M.F} (hS : mem_polar_cone_1 S) (h_loc_8328 : bou_100 Z S) (ht : mem_polar_cone_1 t) (h_le_4259 : bou_100 W₀ t)
    (htP : satisfies_masked_bounds h t) (p : PadicComplexValuation L) : 0 ≤ (h.exists_alg_closed_valuation_extension p).b S ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) := by
  haveI := h.is_dense_of_hypotheses
  have h0 : matrix_family_bilinear_form t S = 0 := PrimeLocalAnalysis.bilinear_form_eq_zero_of_indep matrix_field_condition ht h_le_4259 h_loc_8328
  have hc : matrix_family_bilinear_form S.exists_maximal_ideal_of_valuation t.exists_maximal_ideal_of_valuation = 0 := by
    rw [Mri_100.bilinear_form_centered (h.exists_alg_closed_valuation_extension p).pairing_singleton_eq_integral, PrimeLocalAnalysis.mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average hS, matrix_family_pairing_comm, h0]; ring
  exact hc ▸ ((h.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le S t).1

end com_125.Field.Quantitative_1.ScaleStepHypotheses
