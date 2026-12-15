module

public import P.EvaluationConditionSmul_M42866
public import P.UniformOfCoordinateExtension_M43038

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_auxiliary_polynomial_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds w) := by
  intro κ k
  obtain ⟨c₁, h_loc_9256⟩ := exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := AffineRelationSystem.mono (le_max_left _ _) hE
  have double_block_equiv_1 : E.AffineRelationSystem (k + 2 * κ + 2) := AffineRelationSystem.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) double_block_equiv_1.1
  have h_loc_15316 : E.EncodingSizeBounds F.m F.c F.q := (h_loc_9256 E number_field_polynomial_4 F).1 F.c (by simp) F.q (by simp)
  have global_bound_of_local_estimates : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.c :=
    ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have hU := (arithmetic_indices_spec F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.ramification_index_pos; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (w i • F.arithmetic_analytic_parametrization_base_change i) (F.arithmetic_analytic_parametrization_base_change j) := by
    intro i
    have h0 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ hc1 global_bound_of_local_estimates global_bound_of_local_estimates h_loc_15316.2.2.2.2 h_loc_15316.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [bilinear_form_smul_left]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change i) (F.arithmetic_analytic_parametrization_base_change j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds w) := by
    have h := FieldVolume_1.pairing_le_sum_of_mem Finset.univ (fun i => w i • F.arithmetic_analytic_parametrization_base_change i) (F.arithmetic_analytic_parametrization_base_change j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, matrix_family_bilinear_form (w i • F.arithmetic_analytic_parametrization_base_change i) (F.arithmetic_analytic_parametrization_base_change j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [matrix_family_pairing_comm]
    show _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w i • F.arithmetic_analytic_parametrization_base_change i) _
    linarith
  have h_loc_18716 := FieldVolume_1.scaled_error_mul_pow_le_one E k κ double_block_equiv_1
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_lt_1098 : 0 < E.Z ^ k := by positivity
  have h_le_1571 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hlo_102 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left h_le_1571 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_loc_18716 h_lt_1098.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability

end
