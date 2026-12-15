module
public import P.ProjectiveLineMapCondition_M33943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMoments
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))

theorem real_place_factor_const (y : M.F) (s : OnePoint (ZMod p)) : real_place_factor p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := real_place_factor_add_const N (z := fun _ => (0 : M.F)) (V := y) s (by simp [ContinuousMeasureTheory_1.finite_point_modification_zero_1 N s])
  simpa [ContinuousMeasureTheory_1.finite_point_modification_zero_1 N s] using h

theorem constant_family_sum (y : M.F) : projective_scalar_extension N (fun _ => y) = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ ((N.card : ℝ≥0) • y) := by
  have H := projective_line_map_condition N (fun _ => y)
  have hfin : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) ((N.card : ℝ≥0) • y)).transcendental_parameter_condition := by
    unfold TranscendentalParameter.transcendental_parameter_condition
    rw [TranscendentalParameter.specialization_relation_vanishes]
    exact ENNReal.zero_ne_top
  refine (H.eq_of_le_of_coatom hfin ?_).symm
  have hn : isi_100 (projective_scalar_extension N fun _ => y) = (N.card : ℝ) * isi_100 y := by
    unfold projective_scalar_extension
    rw [finite_modification_invariant p _ _ (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (OnePoint.infty))]
    have e := real_place_factor_const N y OnePoint.infty
    unfold real_place_factor at e
    rw [e, gauss_valuation_smul]
    simp
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings, Finset.sum_const, Finset.card_map, hn,
    ← pairing_self_eq_norm_sq (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) ((N.card : ℝ≥0) • y)), TranscendentalParameter.bilinear_form_eq_of_frame, bilinear_form_smul_invariant, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * isi_100 y)]

end com_125.Cone.PrimeMoments
