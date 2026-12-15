module
public import P.IsTranscendenceBasisSumElim_M90161
import P.SublatticeWeightTop_M83406
import P.FiltrationDegreeResidual_M68759
import P.LintegralWeightedMeasureLe_M36691
import P.BoundedFiltration_M26432
import P.GeneratedSublatticeSinf_M46035
import P.ExistsMaximalIdealOfValuation_M27479
import P.ResidueMapPreservesInvariants_M61309
import P.PrimeWeightBoundOfUniformEstimate_M53282
import P.DistSqEqSymmIntegral_M12889

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem integrable_step_statistic (hy : h.type_a_weight_parity_condition y) : Integrable fun a => h.finite_model_statistic (y.step a) := ArithmeticMeasure_6.integrable_step_statistic h hy

theorem lie_word_height_nonneg (hy : h.type_a_weight_parity_condition y) : 0 ≤ h.height_1 y := ArithmeticMeasure_6.lie_word_height_nonneg h hy

theorem number_field_height_zero_1 : h.height_1 0 = 0 := ArithmeticMeasure_6.number_field_height_zero_1 h

theorem height_invariant_of_parity (g : configuration_permutation_subgroup prime_measure_index) (hy : h.type_a_weight_parity_condition y) : h.height_1 (h.W.aeval_preserves_congruence g y) = h.height_1 y := ArithmeticMeasure_6.height_invariant_of_parity h g hy

theorem height_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.height_1 ((ξ • y).represents_ultralimit_scalar_action c) = ξ * h.height_1 y :=
  ArithmeticMeasure_6.height_smul_translate h ξ c y

theorem exists_agreeing_functional (hy : h.type_a_weight_parity_condition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.height_1 (y.modular_transition δ θ hδ) ≤ h.height_1 y := ArithmeticMeasure_6.exists_agreeing_functional h hy hδ

theorem height_weight_transform_le (hy : h.type_a_weight_parity_condition y) (a : ℝ≥0) : h.height_1 (y.prime_weight_bound_of_uniform_estimate a) ≤ h.height_1 y := ArithmeticMeasure_6.height_weight_transform_le h hy a

theorem finite_chart_images (g : configuration_permutation_subgroup prime_measure_index) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (h.W.aeval_preserves_congruence g y) := ArithmeticMeasure_6.finite_chart_images h g hy

theorem weight_parity_smul (ξ : ℝ≥0) (c : ℝ) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition ((ξ • y).represents_ultralimit_scalar_action c) := ArithmeticMeasure_6.weight_parity_smul h ξ c hy

theorem parity_modular_transition {δ θ : ℝ} (hδ : 0 < δ) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (y.modular_transition δ θ hδ) := ArithmeticMeasure_6.parity_modular_transition h hδ hy

theorem weight_parity (a : ℝ≥0) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (y.prime_weight_bound_of_uniform_estimate a) := ArithmeticMeasure_6.weight_parity h a hy

theorem estimate_add_pairing_le (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) : h.type_a_weight_parity_condition (y ⊞₂ z) := ArithmeticMeasure_6.estimate_add_pairing_le h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  ArithmeticMeasure_6.mono hr hR hB

theorem exists_bounded_local_ideal_expansion : h.IsRat 0 0 0 := ArithmeticMeasure_6.exists_bounded_local_ideal_expansion

theorem aeval_preserves_congruence (hr : h.IsRat y R B) (g : configuration_permutation_subgroup prime_measure_index) : h.IsRat (h.W.aeval_preserves_congruence g y) R B := ArithmeticMeasure_6.aeval_preserves_congruence hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := ArithmeticMeasure_6.smul hr c

theorem exists_maximal_ideal_of_valuation (hy : h.type_a_weight_parity_condition y) (hR : filtration_level_condition y R) : h.IsRat y.exists_maximal_ideal_of_valuation (R + |y.mul_volume_ball_le_lintegral_of_circle_average|) (h.height_1 y) := ArithmeticMeasure_6.exists_maximal_ideal_of_valuation hy hR

theorem prime_weight_bound_of_uniform_estimate (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (a + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average|) B := ArithmeticMeasure_6.prime_weight_bound_of_uniform_estimate hr a

theorem modular_transition (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.type_a_weight_parity_condition w ∧ scale_radius_condition w δ R' ∧ h.height_1 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ :=
  ArithmeticMeasure_6.modular_transition hr hδ hR

end IsRat

end Ext

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {y z : h.W.M.F}

theorem residue_map_permute (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : h.map_105 p (h.W.aeval_preserves_congruence g y) = (h.A.res p.1.P).aeval_preserves_congruence g (h.map_105 p y) :=
  PlaceMeasure_3.residue_map_permute h p g y

theorem residue_map_preserves_invariants (y : h.W.M.F) : (h.map_105 p y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (h.map_105 p y) = isi_100 y :=
  PlaceMeasure_3.residue_map_preserves_invariants h p y

theorem dist_map_to_residue_field_le (y z : h.W.M.F) : dist (h.map_105 p y) (h.map_105 p z) ≤ dist y z :=
  PlaceMeasure_3.dist_map_to_residue_field_le h p y z

theorem scale_radius_map_residue {δ R : ℝ} :
    (filtration_level_condition y R → filtration_level_condition (h.map_105 p y) R) ∧ (scale_radius_condition y δ R → scale_radius_condition (h.map_105 p y) δ R) :=
  PlaceMeasure_3.scale_radius_map_residue h p

theorem map_to_residue_field_apply_of_eventual_model (x : configuration_space prime_measure_index) (hx : x.EventualResidueModel) : h.map_105 p (h.W.F x) = (h.A.res p.1.P).F x :=
  PlaceMeasure_3.map_to_residue_field_apply_of_eventual_model h p x hx

theorem equivariant_permutation (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) :
    (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.aeval_preserves_congruence g y) = (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent y) :=
  NormalizedMeasureAction_1.equivariant_permutation h p g y

theorem pairing_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (z : h.W.M.F) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) :
    (h.exists_alg_closed_valuation_extension p).b (h.W.aeval_preserves_congruence g z) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) = (h.exists_alg_closed_valuation_extension p).b z n :=
  NormalizedMeasureAction_1.pairing_action_invariant h p g z n

theorem dist_eq_coordinate_dist {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x')) = dist (h.W.F x).exists_maximal_ideal_of_valuation (h.W.F x').exists_maximal_ideal_of_valuation :=
  NormalizedMeasureAction_1.dist_eq_coordinate_dist h p hx hx'

theorem valuation_extension_weight_eq (y z : h.W.M.F) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) :=
  NormalizedMeasureAction_1.valuation_extension_weight_eq h p y z

theorem bilinear_form_le_residue (y z : h.W.M.F) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ matrix_family_bilinear_form (h.map_105 p y).exists_maximal_ideal_of_valuation (h.map_105 p z).exists_maximal_ideal_of_valuation :=
  NormalizedMeasureAction_1.bilinear_form_le_residue h p y z

theorem pair_form_comparison (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.map_105 p (y ⊞₂ z)) (h.map_105 p y ⊞₂ h.map_105 p z) ^ 2 +
        2 * (matrix_family_bilinear_form (h.map_105 p y).exists_maximal_ideal_of_valuation (h.map_105 p z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) = 8 * R * h.local_pair_estimate p y z R :=
  PlaceMeasure_4.pair_form_comparison h p hy hz hR

theorem exists_close_prime_approximation {extension_set_of_finset : ℝ} (hB : h.measure_bound_condition extension_set_of_finset) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : PadicComplexValuation L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.type_a_weight_parity_condition (y' ⊞₂ z') ∧ filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.height_1 (y' ⊞₂ z') ≤ B + B' + extension_set_of_finset * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, f q * h.log_place_weight q ≤ B + B' + extension_set_of_finset * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.map_105 q (y' ⊞₂ z')) (h.map_105 q y' ⊞₂ h.map_105 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.map_105 q y') (h.map_105 q z') ^ 2 + 8 * S * f q :=
  PlaceMeasure_4.exists_close_prime_approximation h hB hy hz hδ hR hR'

end MaskedCoefficientBounds

end com_125.Field
