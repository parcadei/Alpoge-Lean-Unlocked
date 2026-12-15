module

public import P.ConfigurationMapNormalization_M39691
public import P.SevenLeScale_M02033
public import P.ExistsRightInverseMinorBound_M28884

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisWitnesses

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scalar_of_preserves_annihilator : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      GeneratedFunctionAlgebra.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ R.Z ∧ SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.sc.n GeneratedFunctionAlgebra.q ∧
      0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ∧ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ≤ R.β * R.Z ∧ (R.r' : ℝ) * GeneratedFunctionAlgebra.a₀ ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨modular_invariant_identity, hF⟩ := hF h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨h_mem_1595, h_arg_937, hB⟩ := RightInverseMinors.exi_138 ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max modular_invariant_identity h_mem_1595, fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hxF : modular_invariant_identity ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxB : h_mem_1595 ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_loc_5708, -, -, -, -, -, hP, -⟩ := hF GeneratedFunctionAlgebra R hxF
  obtain ⟨h_arg_1609, h_loc_14407⟩ := hB GeneratedFunctionAlgebra.x hxB
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans h_arg_937 hxB
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have h_loc_23286 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have hS := GeneratedFunctionAlgebra.exists_normal_closure_valuations
  have pol_110 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power]
  have h_le_3732 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_le_1780 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110)) hS.lower_scale_ge
  have h_le_6472 : GeneratedFunctionAlgebra.sc.lo ≤ GeneratedFunctionAlgebra.sc.Y := GeneratedFunctionAlgebra.sc.lower_scale_le_height
  have h_loc_3706 : Real.log GeneratedFunctionAlgebra.sc.Y ≤ B * Real.log GeneratedFunctionAlgebra.x := hS.log_scale_le_3
  have hn : GeneratedFunctionAlgebra.sc.n = ⌈GeneratedFunctionAlgebra.x⌉₊ := hS.n_eq
  have hnx : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_loc_13823 : (5 : ℝ) ≤ Q := by exact_mod_cast R.five_le_q
  have h_ne_zero_467 : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.q_le_initial_bound
  have h_le_5844 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_le_3482 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) h_ne_zero_467
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have h_loc_14989 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have h_le_5503 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x := by
    have h1 := Real.log_le_log (by linarith) R.modulus_le_two_mul_pow
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have h_le_2599 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have h_loc_20770 := GeneratedFunctionAlgebra.sq_le_log
  have h_le_2893 := GeneratedFunctionAlgebra.log_modulus_le
  have h_mem_1226 : (0 : ℝ) < GeneratedFunctionAlgebra.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero GeneratedFunctionAlgebra.modulus_ne_zero.out)
  have h_lt_746 : Real.log GeneratedFunctionAlgebra.q < (R.r' + 1) * Real.log Q + GeneratedFunctionAlgebra.sc.n * Real.log R.q₀ + 3 * Real.log GeneratedFunctionAlgebra.sc.lo := by
    have h := Real.log_lt_log h_mem_1226 R.q_lt_scale_product
    have h_ne_zero_983 : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have h_loc_17309 : ((R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have h_ne_zero_450 : (GeneratedFunctionAlgebra.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero h_ne_zero_983 h_loc_17309) h_ne_zero_450, Real.log_mul h_ne_zero_983 h_loc_17309, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have h_le_5574 : Real.log GeneratedFunctionAlgebra.sc.lo ≤ B * Real.log GeneratedFunctionAlgebra.x :=
    le_trans (Real.log_le_log (by linarith) h_le_6472) h_loc_3706
  have e1 : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log Q ≤ (GeneratedFunctionAlgebra.x + 1) * Real.log K₀ :=
    mul_le_mul hnx h_le_3482 (by linarith) (by linarith)
  have e2 : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log R.q₀ ≤ (GeneratedFunctionAlgebra.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log GeneratedFunctionAlgebra.x) :=
    mul_le_mul hnx h_le_5503 h_le_2599 (by linarith)
  have spe_100 : Real.log K₀ ≤ (GeneratedFunctionAlgebra.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have h_loc_16751 : (GeneratedFunctionAlgebra.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, spe_100, h_le_5574, h_arg_1609, h_loc_20770, h_lt_746, h_le_3482]
  have hnr : GeneratedFunctionAlgebra.sc.n ≤ R.r' := by
    have : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right h_loc_16751 (by linarith)
    exact_mod_cast this
  have h_lt_421 : (0 : ℝ) < Q := by linarith
  have h_loc_2438 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h_le_1780)
  have h_loc_16921 : (Q : ℝ) ^ R.r' ≤ GeneratedFunctionAlgebra.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left h_loc_2438 (pow_pos h_lt_421 _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.sc.lo ^ 3 := by ring
      _ ≤ GeneratedFunctionAlgebra.q := R.scale_product_le
  have h_loc_12786 : (R.r' : ℝ) * Real.log Q ≤ Real.log GeneratedFunctionAlgebra.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos h_lt_421 _) h_loc_16921
  have h_loc_6796 : (R.r' : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_5844
    linarith
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.parameter_nonneg
  have h_loc_19084 : GeneratedFunctionAlgebra.x ^ (120 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_loc_18237 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have map_zeta_ratio : (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul h_loc_18237 h_loc_19084 (by positivity) (by positivity)) R.power_product_le_z
  have h_loc_10336 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_loc_23508 : GeneratedFunctionAlgebra.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) h_loc_10336) map_zeta_ratio
  have h_le_6902 : (8 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x) 112)
  have h_le_3716 : 8 * GeneratedFunctionAlgebra.x ^ 8 ≤ GeneratedFunctionAlgebra.x ^ 120 := by
    have h1 : GeneratedFunctionAlgebra.x ^ 120 = GeneratedFunctionAlgebra.x ^ 8 * GeneratedFunctionAlgebra.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h_le_6902 (by positivity)
  have h_le_5665 : GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_8449 : 2 * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 120 := by linarith [h_le_3716, h_le_5665, sq_nonneg GeneratedFunctionAlgebra.x]
  have h_loc_12155 : 3 * GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have h_loc_10925 : GeneratedFunctionAlgebra.x + 1 ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := by linarith
  have ha₀ : GeneratedFunctionAlgebra.a₀ = GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := rfl
  have h_loc_8926 : GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul = 2 * GeneratedFunctionAlgebra.x ^ 2 * GeneratedFunctionAlgebra.a₀ := rfl
  have h_lt_1262 : 0 ≤ GeneratedFunctionAlgebra.a₀ := by rw [ha₀]; positivity
  have h_loc_14375 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_le_2224 : GeneratedFunctionAlgebra.sc.n ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have h_le_6454 : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, GeneratedFunctionAlgebra.sc.seven_le_scale]
  obtain ⟨hA1, hA2⟩ := h_loc_5708
  have h_lt_1209 : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.lower_scale_eq]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * GeneratedFunctionAlgebra.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_le_8449 h_loc_14375.le) map_zeta_ratio
  have hP1 : (1 : ℝ) ≤ Fintype.card R.FinitePadicDifferentialData := by
    have : 0 < Fintype.card R.FinitePadicDifferentialData := by
      have : 0 < R.exists_denominator_dual_derivation_basis := by unfold AuxiliaryParameterBounds.exists_denominator_dual_derivation_basis log_interval_count; omega
      have : 0 < GeneratedFunctionAlgebra.I := R.I_pos
      simp only [AuxiliaryParameterBounds.FinitePadicDifferentialData, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans h_loc_6796 (le_trans h_le_8449 h_loc_23508), le_trans hnx (le_trans h_loc_10925 (le_trans h_le_8449 h_loc_23508)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_6454 h_le_2224) h_lt_1209) hA1) hA2,
    by rw [h_loc_8926]; positivity, ?_, ?_, ?_⟩
  · rw [h_loc_8926, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ h_loc_14375]
    have := mul_le_mul_of_nonneg_left hZ2 h_lt_1262
    linarith
  · rw [h_loc_8926]
    exact mul_le_mul_of_nonneg_right h_loc_6796 h_lt_1262
  · have h_loc_22522 : GeneratedFunctionAlgebra.x ^ (-8 : ℝ) = (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_diff : (0 : ℝ) < R.Z := by linarith [R.number_field_measure_eq]
    have key : 8 * (Fintype.card R.FinitePadicDifferentialData : ℝ) * GeneratedFunctionAlgebra.x ^ 8 ≤ GeneratedFunctionAlgebra.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.FinitePadicDifferentialData : ℝ) * (8 * GeneratedFunctionAlgebra.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans h_le_3716 h_loc_23508) (by positivity) h_diff.le
      have h2 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 h_loc_10336
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [h_loc_22522, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have h_loc_23887 : (0 : ℝ) < GeneratedFunctionAlgebra.x ^ 8 := by positivity
    have lhs : 2 * (GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) =
        GeneratedFunctionAlgebra.a₀ * (8 * Fintype.card R.FinitePadicDifferentialData) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ 8)⁻¹ = GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.I / GeneratedFunctionAlgebra.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) h_loc_23887]
    have := mul_le_mul_of_nonneg_left key h_lt_1262
    linarith

end ExtendedRiemannHypothesis_1.GaloisWitnesses
