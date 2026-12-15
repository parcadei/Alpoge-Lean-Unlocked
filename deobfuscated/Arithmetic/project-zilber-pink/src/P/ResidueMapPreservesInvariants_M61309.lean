module
public import P.IsTranscendenceBasisSumElim_M90161
import P.SublatticeWeightTop_M83406
import P.FiltrationDegreeResidual_M68759
import P.LintegralWeightedMeasureLe_M36691
import P.BoundedFiltration_M26432
import P.GeneratedSublatticeSinf_M46035
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.DenseRationalPlaceSystem_M32461
import P.ResidueWeightEqSucc_M71103
import P.PairingLeAndNormEq_M20991
import P.FiltrationLevelConditionBoundedFiltrat_M52114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_3
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {y z : h.W.M.F}

theorem residue_map_permute (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : h.map_105 p (h.W.aeval_preserves_congruence g y) = (h.A.res p.1.P).aeval_preserves_congruence g (h.map_105 p y) := by
  apply Mri_100.ext; funext a
  simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step, NormalizedMeasureAction.action_step]
  rw [h.residue_specialization_of_le, h.residue_specialization_of_le]
  exact h.specialize_action p.1.P p.2 p.1.ι g _

theorem residue_map_preserves_invariants (y : h.W.M.F) : (h.map_105 p y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (h.map_105 p y) = isi_100 y := by
  exact ⟨Mri_100.map_filtration_value (h.res p).red (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top y,
    (Mri_100.IntegrableFunctions_2.pairing_le_and_norm_eq (h.res p).red (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top y y).2⟩

theorem dist_map_to_residue_field_le (y z : h.W.M.F) : dist (h.map_105 p y) (h.map_105 p z) ≤ dist y z := by
  unfold MaskedCoefficientBounds.map_105 GradedCoefficientSystem.map_105
  simpa using (Mri_100.lipschitz_with_one_pullback (h.res p).red (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top).dist_le_mul y z

theorem scale_radius_map_residue {δ R : ℝ} :
    (filtration_level_condition y R → filtration_level_condition (h.map_105 p y) R) ∧ (scale_radius_condition y δ R → scale_radius_condition (h.map_105 p y) δ R) := by
  exact PrimeLocalAnalysis.scale_radius_pullback (h.res p).red (fun S => (h.res p).eventually_exists_bounded_ratio_multiplier_1 S) (h.res p).red_top

theorem map_to_residue_field_apply_of_eventual_model (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) : h.map_105 p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply Mri_100.ext; funext a
  simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  rw [h.step_eq_ext x a hx, h.residue_specialization_of_le, h.prime_set_condition p.1.P p.2 p.1.ι, ← h.A.map_to_residue_field_apply_of_eventual_model p.1.P hx, DenseRationalPlaceSystem.map_to_residue_field_step]

end com_125.Field.PlaceMeasure_3
