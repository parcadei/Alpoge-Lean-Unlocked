module
public import P.BilinearFormLowerBound_M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem projective_pairing_bound (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : scalar_extension_condition_1 p M} (hfin : hb.transcendental_parameter_condition)
    {D o o' h_arg_8368 exists_finite_span_of_integral_generators S : ℝ} (h0 : D - o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : K) : OnePoint K) (t • F) hb + exists_finite_span_of_integral_generators)
    (hw : matrix_family_bilinear_form (hb.exi_113 w) F ≤ o') (con_105 : hb.coefficient_bound_of_algebraic_independence + S ≤ D + o) (hS : h_arg_8368 ≤ S) :
    h_arg_8368 ≤ exists_finite_span_of_integral_generators + 2 * o + t * o' := by
  have h1 := bilinear_form_lower_bound_2 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : matrix_family_bilinear_form (hb.exi_113 w) (t • F) = t * matrix_family_bilinear_form (hb.exi_113 w) F := matrix_family_bilinear_form_smul_right _ _ _
  have h3 : (t : ℝ) * matrix_family_bilinear_form (hb.exi_113 w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end com_125.Field.subspace_bound_condition
