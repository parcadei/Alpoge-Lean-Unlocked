import P.LevelParameters_M14276

noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : LevelParameters d n)

theorem log_bound_eq_prime_sum_div_pow (i : ℕ) : K.number_field_rank_parameter i = K.prime_sum_constant / (K.Q : ℝ) ^ i := rfl

theorem log_bound_zero : K.number_field_rank_parameter 0 = K.prime_sum_constant := by
  rw [log_bound_eq_prime_sum_div_pow, pow_zero, div_one]

theorem log_bound_mul (i j : ℕ) :
    K.number_field_rank_parameter i * K.number_field_rank_parameter j = K.number_field_rank_parameter (i + j) * K.prime_sum_constant := by
  simp only [log_bound_eq_prime_sum_div_pow, pow_add]
  ring

theorem log_bound_shift_identity (i : ℕ) :
    K.prime_sum_constant_3 * K.number_field_rank_parameter i = K.number_field_rank_parameter (i + 13) * K.J := by
  simp only [log_bound_eq_prime_sum_div_pow, prime_sum_constant_3, pow_add]
  ring

end LevelParameters

namespace LevelParameters.LargeParameterBounds
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n} (h : K.LargeParameterBounds)
include h

theorem hundred_le_q : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hundred_le_Q
theorem one_le_scale_q : (1 : ℝ) ≤ K.Q := by linarith [h.hundred_le_q]
theorem re_quadratic_form_pos : (0 : ℝ) < K.Q := by linarith [h.hundred_le_q]
theorem nat_cast_le_parameter : (n : ℝ) ≤ K.Q := by exact_mod_cast h.scale_error_le_fourth_pow
theorem q_pow_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.re_quadratic_form_pos i
theorem one_le_scale_pow_1 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_scale_q
theorem scale_pow_mono {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.one_le_scale_q hij
theorem hundred_mul_pow_le_pow {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.hundred_le_q (h.q_pow_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.scale_pow_mono hij
theorem hundred_mul_pow_le_pow_1 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.hundred_mul_pow_le_pow hij
theorem one_le_scale_pow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_scale_pow_1 i
theorem eventually_one_le_scale : 1 ≤ K.J := (h.one_le_scale_pow_1 60).trans h.scale_power_mul_succ_le
theorem scale_j_pos : 0 < K.J := one_pos.trans_le h.eventually_one_le_scale
theorem one_le_prime_sum_constant : 1 ≤ K.prime_sum_constant := (h.one_le_scale_pow_1 60).trans h.q_pow_le
theorem prime_constant_pos : 0 < K.prime_sum_constant := one_pos.trans_le h.one_le_prime_sum_constant
theorem geometric_scale_separation {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.q_pow_pos j) (h.q_pow_pos i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.hundred_mul_pow_le_pow hij) hx |>.trans_eq' (by ring)
theorem cancel_scale_powers (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.q_pow_pos a).ne'
  have := (h.q_pow_pos i).ne'
  rw [e, pow_add]
  field_simp
theorem log_scale_pos (i : ℕ) : 0 < K.number_field_rank_parameter i := div_pos h.prime_constant_pos (h.q_pow_pos i)
theorem log_scale_antitone {i j : ℕ} (hij : i ≤ j) : K.number_field_rank_parameter j ≤ K.number_field_rank_parameter i :=
  div_le_div_of_nonneg_left h.prime_constant_pos.le (h.q_pow_pos i) (h.scale_pow_mono hij)
theorem hundred_mul_scale_le {i j : ℕ} (hij : i < j) :
    100 * K.number_field_rank_parameter j ≤ K.number_field_rank_parameter i :=
  h.geometric_scale_separation h.prime_constant_pos.le hij
theorem pow_mul_log_bound_shift {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.number_field_rank_parameter j = K.number_field_rank_parameter i :=
  h.cancel_scale_powers _ e
theorem mul_log_bound_succ (i : ℕ) : K.Q * K.number_field_rank_parameter (i + 1) = K.number_field_rank_parameter i := by
  simpa using h.pow_mul_log_bound_shift (a := 1) (i := i) rfl
theorem one_le_number_field_log_bound_of_le_sixty {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.number_field_rank_parameter i :=
  ((one_le_div (h.q_pow_pos 60)).2 h.q_pow_le).trans (h.log_scale_antitone hi)
theorem prime_sum_constant_pos : 0 < K.prime_sum_constant_3 := div_pos h.scale_j_pos (h.q_pow_pos 13)
theorem power_mul_prime_sum_constant_eq_target : (K.Q : ℝ) ^ 13 * K.prime_sum_constant_3 = K.J :=
  mul_div_cancel₀ _ (h.q_pow_pos 13).ne'
theorem residue_constant_le_one : K.level.residue_constant_2 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.q_pow_pos 60)).2 (h.one_le_scale_pow_1 60))
theorem eta_le_one : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.q_pow_pos 60)).2 (h.one_le_scale_pow_1 60))
theorem base_constant_pos : 0 < K.D₀ := h.scale_j_pos.trans_le h.low.2.2.1
theorem first_scale_nonneg : 0 ≤ K.μ := h.prime_density_constant.1.trans h.prime_density_constant.2.1
theorem pow_mul_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.q_pow_pos 20).le).trans h.prime_density_constant.2.2).trans
    (mul_le_of_le_one_left h.first_scale_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.one_le_scale_pow_1 20) h.eventually_one_le_scale).trans h.pow_mul_le_mu
theorem lt_level_place_card {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.finite_place_sum_bound.card :=
  hx.trans_lt h.log_terms_le_fractional_powers
theorem one_le_power_representation : 1 ≤ K.ρ := by exact_mod_cast h.one_le_prime_sum_constant.trans h.low.2.2.2
theorem prime_sum_constant_sq : K.prime_sum_constant_2 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.parameter_nonneg_4.trans h.int_to_lex_product.2.1)
theorem prime_sum_constant_bounds :
    57 / 100 * K.prime_sum_constant ≤ K.prime_sum_constant_2 ∧ K.prime_sum_constant_2 ≤ 64 / 100 * K.prime_sum_constant := by
  have := h.prime_constant_pos
  obtain ⟨h₁, h₂, h₃⟩ := h.int_to_lex_product
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem prime_sum_constant_pos_1 : 0 < K.prime_sum_constant_2 :=
  lt_of_lt_of_le (by linarith [h.prime_constant_pos]) h.prime_sum_constant_bounds.1
theorem level_parameter_bound_1 : n * K.level.κ ≤ 2 / 5 * K.Q * K.prime_sum_constant ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.prime_sum_constant ^ 2) :=
        mul_le_mul h.nat_cast_le_parameter (h.int_to_lex_product.2.1.trans h.int_to_lex_product.2.2) K.level.parameter_nonneg_4 h.re_quadratic_form_pos.le
    _ = _ := by ring
theorem log_bound_ceil_bounds :
    K.number_field_rank_parameter 4 ≤ (⌈K.number_field_rank_parameter 4⌉₊ : ℝ) ∧ (⌈K.number_field_rank_parameter 4⌉₊ : ℝ) ≤ 2 * K.number_field_rank_parameter 4 ∧
      0 < ⌈K.number_field_rank_parameter 4⌉₊ ∧ ⌈K.number_field_rank_parameter 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.log_scale_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.log_scale_pos 4).le, h.one_le_number_field_log_bound_of_le_sixty (i := 4) (by norm_num)]
  · exact ((h.log_scale_antitone (Nat.zero_le 4)).trans_eq K.log_bound_zero).trans h.low.2.2.2

end LevelParameters.LargeParameterBounds

end ExplicitBounds_1.RationalUltrascale
