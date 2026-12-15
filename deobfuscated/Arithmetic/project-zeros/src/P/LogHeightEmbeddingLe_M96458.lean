module
public import P.SquareCornerBounds_M05641
public import P.ExistsUniformFiniteBallConstant_M05470
public import P.LeSqrtMulRpowOfSqLe_M59293
public import P.SequencePairingEstimate_M49828
public import P.FiniteProjectiveSetEstimate_M92779
public import P.SwapIntegerIndices_M82098
public import P.WeightedMatrixConditionResidue_M40657
public import P.UpZero_M08839
public import P.Prime_NNReal_M91942
public import P.LocalExponentSumSubCorrection_M59763

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_height_embedding_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : LocallyPermutationInducedMap w.toExt)
    (p : PadicComplexValuation L) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S),
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) ≤
      matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + K * Q.AnalyticActionHypotheses ^ K * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_uniform_finite_ball_constant (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := exists_uniform_ball_constant (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := finite_type_comparison (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ ist_101 ite_101 h_arg_11094 h_arg_10458 ite_102 fou_104 iterate_five_apply iterate_six_apply N mul_le_two_pow Alg_100 parameter_product_le_degree_1 C one_le_gamma_right gamma_le_two_pow cp p S Q
  have hj := h₁ w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C cp p S Q
  set e : ℝ := (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.hundred_le_thirtieth_power])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.parameter_nonneg_3]) _
  have int_109 : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.AnalyticActionHypotheses ^ k ≤ Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.one_le_action_parameter hk
  have h_diff : 0 ≤ Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.one_le_action_parameter]) _
  have hb₁ : K₁ * Q.AnalyticActionHypotheses ^ K₁ * e ≤ K₁ * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (int_109 _ (by linarith)) (by linarith)) he0
  have hs : matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + (K₂ + K₃) * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.exists_uniform_weight_relation with ha | ha
    · have h := h₂ w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C cp p S Q ha
      have hb : K₂ * Q.AnalyticActionHypotheses ^ K₂ * e ≤ K₂ * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (int_109 _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_diff) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C cp p S Q ha
      have hb : K₃ * Q.AnalyticActionHypotheses ^ K₃ * e ≤ K₃ * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (int_109 _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.AnalyticActionHypotheses ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_diff) he0
      nlinarith
  nlinarith

end ExtendedRiemannHypothesis_1.GaloisAction
