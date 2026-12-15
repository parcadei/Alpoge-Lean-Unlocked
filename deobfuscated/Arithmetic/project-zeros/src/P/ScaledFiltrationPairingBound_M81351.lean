module
public import P.BilinearFormLowerBound_M35417

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field.subspace_bound_condition

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem scaled_filtration_pairing_bound (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : scalar_extension_condition_1 p M} (hfin : hb.transcendental_parameter_condition)
    {D m o₁ o₂ θ h_arg_8368 exists_finite_span_of_integral_generators S : ℝ} (h0 : D + t * m - o₁ ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : K) : OnePoint K) (t • F) hb + exists_finite_span_of_integral_generators)
    (hw : matrix_family_bilinear_form (hb.exi_113 w) F ≤ m + θ) (con_105 : hb.coefficient_bound_of_algebraic_independence + S ≤ D + o₂) (hS : h_arg_8368 ≤ S) :
    h_arg_8368 ≤ exists_finite_span_of_integral_generators + o₁ + o₂ + t * θ := by
  have h1 := bilinear_form_lower_bound_2 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : matrix_family_bilinear_form (hb.exi_113 w) (t • F) = t * matrix_family_bilinear_form (hb.exi_113 w) F := matrix_family_bilinear_form_smul_right _ _ _
  have h3 : (t : ℝ) * matrix_family_bilinear_form (hb.exi_113 w) F ≤ t * (m + θ) := mul_le_mul_of_nonneg_left hw t.2
  nlinarith

end ExtendedRiemannHypothesis_1.GaloisAction
