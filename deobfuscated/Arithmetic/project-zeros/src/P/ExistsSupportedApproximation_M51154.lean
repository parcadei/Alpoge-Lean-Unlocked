module

public import P.ArithmeticAction_M51426
import P.PairingSingletonEqIntegral_M10549
import P.PairingSingletonEqIntegral_M08187
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.DistDiscretizationLe_M06609
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.NumberFieldGalois_9

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_supported_approximation (h : Ext L) {z : h.W.M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) {J : Finset prime_measure_index} (blo_104 : supported_on_variables J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, admissible_field_set z' ∧ filtration_condition_1 z' ∧ supported_on_variables J z' ∧ dist z z' ≤ ε := by
  have hm : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.prime_weight_bound_of_uniform_estimate A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((Ari_102.Mri_100.IntegralBounds_1.tendsto_filtration_approx z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.prime_weight_bound_of_uniform_estimate A).exists_maximal_ideal_of_valuation, Mri_100.filtration_invariant_eq_zero hm _, ⟨A + |(z.prime_weight_bound_of_uniform_estimate A).mul_volume_ball_le_lintegral_of_circle_average|, ?_⟩, ?_, ?_⟩
  · have hr := (Ari_102.PrimeLocalAnalysis.filtration_level_of_weight_bound A z).represents_ultralimit_scalar_action (-(z.prime_weight_bound_of_uniform_estimate A).mul_volume_ball_le_lintegral_of_circle_average)
    rw [abs_neg] at hr
    exact hr
  · exact com_125.Field.GaloisConjugates.supported_variables_preserved (com_125.Field.GaloisAction_3.GaloisOrbit_3.supported_on_variables_weight_bound blo_104 A)
  · have h1 := Mri_100.dist_sq_eq_base_add_coord_sq hm z (z.prime_weight_bound_of_uniform_estimate A).exists_maximal_ideal_of_valuation
    have h2 := Mri_100.dist_sq_eq_base_add_coord_sq hm z (z.prime_weight_bound_of_uniform_estimate A)
    rw [Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.prime_weight_bound_of_uniform_estimate A).exists_maximal_ideal_of_valuation ^ 2 ≤ dist z (z.prime_weight_bound_of_uniform_estimate A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.prime_weight_bound_of_uniform_estimate A).mul_volume_ball_le_lintegral_of_circle_average)]
    nlinarith [dist_nonneg (x := z) (y := (z.prime_weight_bound_of_uniform_estimate A).exists_maximal_ideal_of_valuation), dist_nonneg (x := z) (y := z.prime_weight_bound_of_uniform_estimate A)]

end ExtendedRiemannHypothesis_1.Sub_100.NumberFieldGalois_9
