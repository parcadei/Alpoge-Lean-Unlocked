module

public import P.ExistsIterateCloseToConstant_M86898
public import P.PolarConeSmulAdd_M19620
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.ScaledFromColsWeightLe_M61185

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem projection_eq_zero_of_polar {x : h.W.M.F} (hx : mem_polar_cone_1 x) : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hc : admissible_point ((0 : h.W.M.F).represents_ultralimit_scalar_action 1) := fun g => by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.permutation_scalar_action, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, pri_109]
  have e := Mri_100.pairing_translate_right x 0 1
  have e0 := (h.mem_polar_cone_iff_pairing_eq_zero _).1 hx _ hc
  rw [bilinear_form_zero_right] at e
  linarith

theorem pairing_lift_eq {x : h.W.M.F} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (y : h.W.M.F) : matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form x y := by
  have hm := com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral h
  rw [com_125.Field.PlaceMeasure_8.NumberFieldIntegration_2.pairing_projection_eq hm, com_125.Field.PlaceMeasure_8.NumberFieldIntegration_2.centered_bilinear_form_eq hm, hx, zero_mul, sub_zero]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages

end
