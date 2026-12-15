module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.MeasureConditionOfLogBound_M48908
public import P.ExistsUniformAuxiliaryParameters_M83872
public import P.PolynomialOrderBoundLe_M28411

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private theorem polynomial_order_bound_le {iterated_ratio_closure : ℝ} (hL : 0 ≤ iterated_ratio_closure) : (polynomial_order_bound iterated_ratio_closure : ℝ) ≤ 4 * iterated_ratio_closure + 1 := by
  unfold polynomial_order_bound
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * iterated_ratio_closure by linarith)
  linarith

private theorem four_mul_le_polynomial_order {iterated_ratio_closure : ℝ} : 4 * iterated_ratio_closure ≤ polynomial_order_bound iterated_ratio_closure := Nat.le_ceil _

private theorem three_le_prime_scale_index {iterated_ratio_closure : ℝ} (hL : 100 ≤ iterated_ratio_closure) : 3 ≤ prime_scale_index iterated_ratio_closure := by
  unfold prime_scale_index polynomial_order_bound
  have : 1 ≤ ⌈4 * iterated_ratio_closure⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem prime_scale_index_le_sq {iterated_ratio_closure : ℝ} (hL : 100 ≤ iterated_ratio_closure) : (prime_scale_index iterated_ratio_closure : ℝ) ≤ iterated_ratio_closure ^ 2 := by
  unfold prime_scale_index
  push_cast
  have := polynomial_order_bound_le (show 0 ≤ iterated_ratio_closure by linarith)
  nlinarith

private theorem scale_estimates_le_pow_max_add_five {iterated_ratio_closure : ℝ} (hL : 100 ≤ iterated_ratio_closure) {c₀ continuous_dbar_norm_sq_sum : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * iterated_ratio_closure + 1) :
    iterated_ratio_closure ^ c₀ + (2 * N + 1) * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum) ≤ iterated_ratio_closure ^ (max c₀ continuous_dbar_norm_sq_sum + 5) ∧
      iterated_ratio_closure ^ c₀ + (12 * N + 2) ≤ iterated_ratio_closure ^ (max c₀ continuous_dbar_norm_sq_sum + 5) := by
  have coefficient_norm_4 : (1 : ℝ) ≤ iterated_ratio_closure := by linarith
  set M := max c₀ continuous_dbar_norm_sq_sum
  set A := iterated_ratio_closure ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ coefficient_norm_4
  have h_loc_14464 : iterated_ratio_closure ≤ A := by
    calc iterated_ratio_closure = iterated_ratio_closure ^ 1 := (pow_one iterated_ratio_closure).symm
      _ ≤ A := pow_le_pow_right₀ coefficient_norm_4 (by omega)
  have h_le_6293 : iterated_ratio_closure ^ 2 ≤ A := pow_le_pow_right₀ coefficient_norm_4 (by omega)
  have h_le_3101 : iterated_ratio_closure ^ c₀ ≤ A := pow_le_pow_right₀ coefficient_norm_4 (by omega)
  have h_le_2007 : iterated_ratio_closure ^ continuous_dbar_norm_sq_sum ≤ A := pow_le_pow_right₀ coefficient_norm_4 (by omega)
  have h_le_2662 : iterated_ratio_closure * iterated_ratio_closure ^ continuous_dbar_norm_sq_sum ≤ A := by
    calc iterated_ratio_closure * iterated_ratio_closure ^ continuous_dbar_norm_sq_sum = iterated_ratio_closure ^ (continuous_dbar_norm_sq_sum + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ coefficient_norm_4 (by omega)
  have period_coordinates_2 : (10 : ℝ) ^ 6 ≤ iterated_ratio_closure ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ iterated_ratio_closure ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : iterated_ratio_closure ^ (M + 5) = A * iterated_ratio_closure ^ 3 := by rw [hA, ← pow_add]
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_5487 : (0 : ℝ) ≤ iterated_ratio_closure ^ continuous_dbar_norm_sq_sum := by positivity
  have h_loc_19016 : (0 : ℝ) ≤ 360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum := by positivity
  have h1 : (2 * N + 1) * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum) ≤ (8 * iterated_ratio_closure + 3) * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum) :=
    mul_le_mul_of_nonneg_right (by linarith) h_loc_19016
  have h_le_1356 : 4000 * A ≤ A * iterated_ratio_closure ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem exists_prime_scale_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 100 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    iterated_ratio_closure ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * iterated_ratio_closure ^ c₀) (iterated_ratio_closure ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => scaled_error iterated_ratio_closure e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (scaled_error iterated_ratio_closure e₀ x : ℝ)) * Real.log q + l * iterated_ratio_closure ^ c) (iterated_ratio_closure ^ c / S) := by
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := ProjectiveKobayashiChain.exists_ultrafilter_error_exponent L
  refine ⟨max c₀ continuous_dbar_norm_sq_sum + 5, ?_⟩
  intro w ω β S G iterated_ratio_closure l b _ e₀ hreg extension_size_le hL h_loc_3728 h_le_110 hLc hl h_loc_18329 h_loc_11775 hem he1 hex uniform_points_of_dehomogenization h_le_1937 hbL hbase q _ h_loc_15316 hbq hq
  set c := max c₀ continuous_dbar_norm_sq_sum + 5 with hc
  have coefficient_norm_4 : (1 : ℝ) ≤ iterated_ratio_closure := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have integral_polynomial_data_1 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_7849 : iterated_ratio_closure ≤ iterated_ratio_closure ^ c := le_self_pow₀ coefficient_norm_4 (by omega)
  have h_le_4770 : iterated_ratio_closure ^ continuous_dbar_norm_sq_sum ≤ S := le_trans (pow_le_pow_right₀ coefficient_norm_4 (by omega)) (hLc.trans integral_polynomial_data_1)
  have h_le_6960 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [h_le_110 P hP]
  have hs : ProjectiveKobayashiChain.SmoothHomogeneousPresentation w ω S G iterated_ratio_closure l b continuous_dbar_norm_sq_sum (prime_scale_index iterated_ratio_closure) :=
    { reg := hreg, extension_le_closure := extension_size_le, prime_level_subgroup_1 := three_le_prime_scale_index hL, FiniteEnumeration_3 := prime_scale_index_le_sq hL, ratio_closure_lower_bound := hL, coordinate_sublattice_1 := h_loc_3728,
      scale_bound := h_le_110, ratio_pow_le := h_le_4770, scale_pow_le := hl, length_sq_le := h_loc_18329, residue_polynomial_1 := h_loc_11775, prime_scale_pow_le := h_le_1937, bL := hbL, step := hD,
      shrink := ProjectiveKobayashiChain.measure_condition_of_log_bound hreg h_le_6960 }
  clear hD
  have he₀ : ProjectiveKobayashiChain.profile_scale_condition l e₀ := ⟨hem, he1, hex, uniform_points_of_dehomogenization⟩
  have hlo_200 := hs.parameter_pos
  have h_loc_1565 := hs.one_le_log_base
  have h_loc_13604 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : ProjectiveKobayashiChain.PositiveTraceInvolution w ω S l e₀ β (b ^ 6) (l * iterated_ratio_closure ^ c₀) (iterated_ratio_closure ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [ProjectiveKobayashiChain.measure_bound_nonneg hlo_200.le e₀, Real.log_nonneg h_loc_13604], le_rfl⟩
  set N := polynomial_order_bound iterated_ratio_closure with h_loc_22791
  have h_loc_4797 : (N : ℝ) ≤ 4 * iterated_ratio_closure + 1 := polynomial_order_bound_le (by linarith)
  have polynomial_relations : 4 * iterated_ratio_closure ≤ N := four_mul_le_polynomial_order
  have analytic_estimate_of_local_bounds : S ^ (1 / 4 : ℝ) ≤ Real.exp (iterated_ratio_closure / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_loc_7281 : Real.exp (iterated_ratio_closure / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have h_exists_167 : (0 : ℝ) < 2 ^ N := by positivity
  have h_loc_21562 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_5996⟩ := scale_estimates_le_pow_max_add_five hL (c₀ := c₀) (continuous_dbar_norm_sq_sum := continuous_dbar_norm_sq_sum) h_loc_4797
  have h_le_1583 : 180 * iterated_ratio_closure ≤ iterated_ratio_closure ^ c := by
    have h_le_2638 : iterated_ratio_closure ^ 3 ≤ iterated_ratio_closure ^ c := pow_le_pow_right₀ coefficient_norm_4 (by omega)
    have h2 : 180 ≤ iterated_ratio_closure * iterated_ratio_closure := by nlinarith
    have : 180 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 3 := by
      calc 180 * iterated_ratio_closure ≤ (iterated_ratio_closure * iterated_ratio_closure) * iterated_ratio_closure := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = iterated_ratio_closure ^ 3 := by ring
    linarith
  have h_loc_3459 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum) := rfl
  have h_le_6741 : 2 * l * S ^ (1 / 4 : ℝ) + (l * iterated_ratio_closure ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * iterated_ratio_closure ^ c₀ + (2 * N + 1) * (l * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)) =
        l * (iterated_ratio_closure ^ c₀ + (2 * N + 1) * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)) := by ring
    rw [this]
    have h_loc_7220 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have h_loc_12196 : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have h_loc_14487 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_loc_7220 3
      have finite_prime_condition_of_max_valuation_diff : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← finite_prime_condition_of_max_valuation_diff, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left exists_mvpolynomial_of_bivariate hlo_200.le, mul_le_mul_of_nonneg_left hLc hlo_200.le]
  have h_loc_2946 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have h_loc_21442 : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hle_121 : iterated_ratio_closure ^ c₀ / S + (12 * N + 2) / S ≤ iterated_ratio_closure ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h_loc_5996 hS0.le
  have h_loc_3752 : iterated_ratio_closure ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine hle_121.trans ?_
    rw [div_le_iff₀ hS0, h_loc_2946]
    exact hLc.trans h_loc_21442
  have number_field_polynomial_4 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, hlo_101⟩ := hs.exists_uniform_auxiliary_parameters he₀ h0 q hbq hq h_loc_21562 h_loc_3459 integral_polynomial_data_1 h_le_6741 h_loc_3752 number_field_polynomial_4
  refine ProjectiveKobayashiChain.base_change_compatibility_mono w hH ?_ (hlo_101.trans hle_121)
  rw [hU] at hB
  unfold ProjectiveKobayashiChain.weight_integral_bound at hB
  have : l * iterated_ratio_closure ^ c₀ + (2 * N + 1) * (l * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)) ≤ l * iterated_ratio_closure ^ c := by
    have e1 : l * iterated_ratio_closure ^ c₀ + (2 * N + 1) * (l * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)) =
        l * (iterated_ratio_closure ^ c₀ + (2 * N + 1) * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left exists_mvpolynomial_of_bivariate hlo_200.le
  have e2 : l * (∫ x, (scaled_error iterated_ratio_closure e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((error_bound_transform (prime_scale_index iterated_ratio_closure))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end com_125.Field.Quantitative_1
