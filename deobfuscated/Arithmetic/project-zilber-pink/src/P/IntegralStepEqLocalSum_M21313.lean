module
public import P.ExistsBoundedEliminantOfInvariantFamil_M27550
import P.ExistsAlgClosedValuationExtension_M10891
import P.Place_M18843
import P.Bounded_M58991
import P.ExistsContinuousPolynomialDividedDiffe_M64608
import P.FiltrationSumProjection_M65838
import P.StepPairingEqIntegral_M95519
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_8
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem integral_step_eq_local_sum (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F)
    (h_loc_21451 : ∀ p, (u p).mul_volume_ball_le_lintegral_of_circle_average = 0) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) :
    ∫ a, exists_bounded_eliminant_of_invariant_family h ν s u (y.step a) = -h.local_divisor_weight ν y + ∑ p ∈ s, h.log_place_weight p * matrix_family_bilinear_form (h.map_105 p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (y.step a)) (ν.n p).pt.1 := fun p =>
    Mri_100.integrable_comp_step_1 hfin (fun S => (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S) (ν.n p).pt.1)
      (by rw [Place_1.local_image_bot]; exact Closed_1.measure_bot_eq_zero (ν.n p).pt.2)
      (by rw [Place_1.image_top_eq_power, Closed_1.LatticeSubobjectRepresentation.relative_weight_at_origin_eq_density (ν.n p).pt.2]; exact ν.compact_chart_density_gluing p)
  have exists_square_parameter_configuration : ∀ p a, (h.map_105 p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  have hip : ∀ p, Integrable fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [exists_square_parameter_configuration, h_loc_21451] using Mri_100.integrable_centered_weighted_tail (h.map_105 p y) (u p)
  have h_loc_2734 : ∀ p, matrix_family_bilinear_form (h.map_105 p y) (u p) = ∫ a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [Mri_100.integrable_and_pairing_eq_integral]; simp [exists_square_parameter_configuration, h_loc_21451]
  have h_loc_3933 : ∀ p, (h.exists_alg_closed_valuation_extension p).b y (ν.n p) =
      ∫ a, (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.exists_alg_closed_valuation_extension p).coefficient_eq_step_integral y hfin _ (ν.compact_chart_density_gluing p)
  have hd := Ext.integrable_step_statistic h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.log_place_weight p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.log_place_weight p)
  have h_loc_15222 : Integrable fun a => h.finite_model_statistic (y.step a) +
      ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [exists_bounded_eliminant_of_invariant_family]
  rw [integral_add h_loc_15222 hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.log_place_weight p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.log_place_weight p)]
  simp only [integral_const_mul, ← h_loc_3933, ← h_loc_2734, MaskedCoefficientBounds.local_divisor_weight, Ext.height_1]
  ring

end com_125.Field.PlaceMeasure_8
