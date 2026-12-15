module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_arithmetic_estimate_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ R.Z ∧ R.log_q_card_factor ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨8, fun GeneratedFunctionAlgebra R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have h_loc_24386 : 0 ≤ GeneratedFunctionAlgebra.x ^ a := Real.rpow_nonneg hx0.le _
  have h_le_4943 : GeneratedFunctionAlgebra.x ^ a ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have ten_101 : 8 * GeneratedFunctionAlgebra.x ^ (a + 3) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
    have h1 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) = GeneratedFunctionAlgebra.x ^ (a + 3) * GeneratedFunctionAlgebra.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : GeneratedFunctionAlgebra.x ^ (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have tan_101 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have h_le_6437 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ GeneratedFunctionAlgebra.x := hx
      _ = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.generator_pow_le_threshold
  have h_loc_4558 : (2 : ℝ) ≤ Real.log R.q₀ := by
    have h_loc_9582 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h_le_6437
    linarith
  have h_lt_1042 : 0 < R.exists_integral_tuple_of_valuation_bound := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6) (by exact_mod_cast R.initial_bound_pos_1)
  have h_le_2373 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    have : GeneratedFunctionAlgebra.η / R.M₀ ≤ GeneratedFunctionAlgebra.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le GeneratedFunctionAlgebra.log_bound_6) (by exact_mod_cast R.initial_bound_pos_1)
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have hpc : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 * R.section_induced_morphism := integrable_scale_le_three_mul h_lt_1042 h_le_2373 (by simpa [AuxiliaryParameterBounds.section_induced_morphism] using h_loc_4558)
  have h_loc_20222 : R.section_induced_morphism = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.FinitePadicDifferentialData : ℝ) = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ 4 * GeneratedFunctionAlgebra.x ^ a * R.q₀ := by
    rw [hcard]
    have h_cont_29 : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 * R.q₀ := by linarith
    have h_loc_7822 : (0 : ℝ) ≤ R.exists_denominator_dual_derivation_basis := Nat.cast_nonneg _
    have h1 : (GeneratedFunctionAlgebra.N : ℝ) + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis ≤ GeneratedFunctionAlgebra.x ^ a + GeneratedFunctionAlgebra.x ^ a * (3 * R.q₀) :=
      add_le_add GeneratedFunctionAlgebra.period_index_le_exp (mul_le_mul GeneratedFunctionAlgebra.mem_section_of_mem_ideal h_cont_29 h_loc_7822 h_loc_24386)
    nlinarith [mul_le_mul_of_nonneg_left tan_101 h_loc_24386]
  have int_109 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ tan_101 (by omega)
    have := R.power_product_le_z
    have hxp : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have h_ne_zero_1133 : (0 : ℝ) ≤ R.q₀ := by linarith
  have h_loc_1357 : 0 ≤ GeneratedFunctionAlgebra.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * GeneratedFunctionAlgebra.x ^ a * R.q₀ ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right h_le_4943 h_ne_zero_1133, mul_le_mul_of_nonneg_right ten_101 h_ne_zero_1133,
      mul_nonneg h_loc_1357 h_ne_zero_1133]
  have hd : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.x := by
    have hdc : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset := GeneratedFunctionAlgebra.w.radial_contraction.finite_conjugates_of_integral_tuple
    have nonvanishing_on_closed_ball_of_frequently := GeneratedFunctionAlgebra.exists_normal_closure_valuations.extension_set_le
    have h_le_2154 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 GeneratedFunctionAlgebra.w.extension_set_of_finset with h1 | h1
    · have : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : GeneratedFunctionAlgebra.x ^ (a + 3) = GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast GeneratedFunctionAlgebra.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.FinitePadicDifferentialData := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := Nat.cast_nonneg _
  have h_lt_1202 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := le_trans (sq_nonneg _) GeneratedFunctionAlgebra.sq_le_log
  have h4 : 0 ≤ 4 * GeneratedFunctionAlgebra.x ^ a * R.q₀ := by positivity
  have hH : R.log_q_card_factor ≤ 4 * GeneratedFunctionAlgebra.x ^ a * R.q₀ * GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) := by
    unfold AuxiliaryParameterBounds.log_q_card_factor
    exact mul_le_mul (mul_le_mul hP hd has_matrix_derivative_at_ratio h4) GeneratedFunctionAlgebra.log_modulus_le h_lt_1202 (mul_nonneg h4 hx0.le)
  have h_loc_9582 : 4 * GeneratedFunctionAlgebra.x ^ a * R.q₀ * GeneratedFunctionAlgebra.x * (2 * GeneratedFunctionAlgebra.x ^ 2) = 8 * GeneratedFunctionAlgebra.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right ten_101 h_ne_zero_1133]

end ExtendedRiemannHypothesis_1.GaloisAction_2
