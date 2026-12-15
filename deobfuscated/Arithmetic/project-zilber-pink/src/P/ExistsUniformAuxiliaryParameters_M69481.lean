module
public import P.SmoothHomogeneousPresentation_M76438

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ProjectiveKobayashiChain
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem PositiveTraceInvolution.mono {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S l : ℝ} {e : ℝ → ℝ≥0} {q : ℕ} [NeZero q] {X X' E E' : ℝ}
    (h : PositiveTraceInvolution w ω S l e q X E) (hX : X ≤ X') (hE : E ≤ E') : PositiveTraceInvolution w ω S l e q X' E' := by
  obtain ⟨B, err, hH, hB, hlo_101⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

theorem sqrt_sixth_pow_mul (b : ℕ) : Nat.sqrt (b ^ 6) * b = b ^ 4 := by
  have : b ^ 6 = b ^ 3 * b ^ 3 := by ring
  rw [this, Nat.sqrt_eq]; ring

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G L l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G L l b continuous_dbar_norm_sq_sum K)
include hs

theorem log_base_nonneg : 0 ≤ Real.log b := le_trans zero_le_one hs.one_le_log_base

theorem fourth_pow_mul_scale_le_sixth : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.scale_pow_le_base
  have h1 := hs.one_le_s
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have h_loc_15306 : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) h_loc_15306

theorem prime_measure_scale_estimate [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : profile_scale_condition l e₀) {X₀ E₀ h_arg_3455 h_arg_11610 : ℝ} {R : ℕ}
    (h_loc_3459 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (integral_polynomial_data_1 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_le_6741 : 2 * l * S ^ (1 / 4 : ℝ) + h_arg_3455 ≤ l * S) (h_loc_3752 : h_arg_11610 ≤ S ^ (-(1 / 2) : ℝ))
    (number_field_polynomial_4 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ h_arg_3455) (hE : E₀ + R * (12 / S) ≤ h_arg_11610)
    (h0 : PositiveTraceInvolution w ω S l e₀ (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, PositiveTraceInvolution w ω S l ((error_bound_transform K)^[r] e₀) (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have h_loc_10578 : 0 ≤ hs.U := by
    unfold U; have := hs.parameter_pos; have := hs.ratio_closure_lower_bound; positivity
  have hb1 := hs.one_le_b
  have h_loc_21307 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_le_1323 : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.log_base_nonneg
  have h_loc_2227 : EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.encoding_size_bounds_const (Nat.le_self_pow (by norm_num) b) (by rw [h_loc_21307]; linarith)
  have h_loc_1645 : EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.encoding_size_bounds_const (Nat.le_self_pow (by norm_num) b) (by rw [h_le_1323]; linarith)
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have h_mem_563 := ih (by omega)
    have h_loc_20222 := he₀.iterate K r
    have hm := measure_bound_le_twice hs.parameter_pos h_loc_20222
    have hm0 := measure_bound_nonneg hs.parameter_pos.le ((error_bound_transform K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have h_loc_24704 : X₀ + 2 * r * hs.U + 2 * hs.U ≤ h_arg_3455 := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.one_le_s; positivity
    have h_loc_23715 : E₀ + r * (12 / S) + 12 / S ≤ h_arg_11610 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.one_le_s; positivity
    have h_loc_19863 : 2 / S + 10 / S = 12 / S := by ring
    have hlo_156 : (0 : ℝ) ≤ 10 / S := by have := hs.one_le_s; positivity
    have h_le_3717 : weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_loc_3459 (by positivity) (by linarith [hs.parameter_pos])]
    have h1 := hs.encoding_modulus_estimate h_loc_20222 h_loc_2227 h_loc_1645 hs.fourth_pow_mul_scale_le_sixth
      (by rw [h_loc_21307]; nlinarith [hs.length_mul_scale_le_growth]) (by linarith) h_mem_563
    have submodule_independence : weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.weight_integral_estimate h_loc_20222 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          weight_integral_bound l ((error_bound_transform K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.weight_integral_scale_estimate (q := b ^ 6) (q₀ := b ^ 4) h_loc_20222 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [h_loc_21307]; exact h_loc_3459)
      (by rw [h_loc_21307, h_le_1323]; exact submodule_independence)
      (by linarith) (sqrt_sixth_pow_mul b).symm h1
    rw [← Function.iterate_succ_apply' (error_bound_transform K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [h_loc_21307, h_le_1323]
      have c1 := hs.weight_integral_estimate h_loc_20222 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.weight_log_cost_le h_loc_20222
      push_cast
      linarith
    · push_cast; nlinarith

end SmoothHomogeneousPresentation

instance ne_zero_log_scale_index {b q : ℕ} [NeZero b] [NeZero q] (j : ℕ) : NeZero (log_scale_index_2 b q j) :=
  ⟨(Nat.one_le_iff_ne_zero.mp (one_le_log_scale_index (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) j))⟩

theorem log_scale_index_le_modulus {b q i : ℕ} (hb : 1 ≤ b) (h_loc_18716 : ∀ j < i, b ^ 4 ≤ log_scale_index_2 b q j) :
    ∀ j ≤ i, log_scale_index_2 b q j ≤ q := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hj' := h_loc_18716 j (by omega)
    have h_le_3601 := ih (by omega)
    rw [log_scale_index_succ]
    have h_ne_zero_1195 : b * b ≤ log_scale_index_2 b q j := le_trans (by nlinarith [Nat.one_le_pow 2 b hb]) hj'
    have h1 : b ≤ Nat.sqrt (log_scale_index_2 b q j) := Nat.le_sqrt.mpr h_ne_zero_1195
    calc Nat.sqrt (log_scale_index_2 b q j) * b ≤ Nat.sqrt (log_scale_index_2 b q j) * Nat.sqrt (log_scale_index_2 b q j) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ log_scale_index_2 b q j := Nat.sqrt_le _
      _ ≤ q := h_le_3601

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G L l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G L l b continuous_dbar_norm_sq_sum K)
include hs

theorem exists_uniform_bound_of_induction [NeZero b] {q : ℕ} [NeZero q] {i : ℕ} (h_loc_18716 : ∀ j < i, b ^ 4 ≤ log_scale_index_2 b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (lie_bracket_eq_zero_of_ne : profile_scale_condition l e') {X₁ E₁ h_arg_3455 h_arg_11610 : ℝ}
    (h_le_6741 : 2 * l * S ^ (1 / 4 : ℝ) + h_arg_3455 ≤ l * S) (h_loc_3752 : h_arg_11610 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ h_arg_3455) (hE : E₁ + i * (10 / S) ≤ h_arg_11610)
    (h0 : PositiveTraceInvolution w ω S l e' (log_scale_index_2 b q i) X₁ E₁) :
    ∀ t ≤ i, PositiveTraceInvolution w ω S l ((error_bound_transform K)^[t] e') (log_scale_index_2 b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have h_loc_10578 : 0 ≤ hs.U := by
    unfold U; have := hs.parameter_pos; have := hs.ratio_closure_lower_bound; positivity
  have hlo_156 : (0 : ℝ) ≤ 10 / S := by have := hs.one_le_s; positivity
  have hb1 := hs.one_le_b
  have tangent_size_one_of_height_axioms : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := log_scale_index_le_modulus hb1 h_loc_18716
  have h_le_6259 : ∀ j ≤ i, Real.log (log_scale_index_2 b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ log_scale_index_2 b q j := by exact_mod_cast one_le_log_scale_index hb1 tangent_size_one_of_height_axioms j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have h_mem_563 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at h_mem_563
    rw [hji]
    have h_loc_20222 := lie_bracket_eq_zero_of_ne.iterate K t
    have hm := measure_bound_le_twice hs.parameter_pos h_loc_20222
    have hm0 := measure_bound_nonneg hs.parameter_pos.le ((error_bound_transform K)^[t] e')
    have h_le_6537 : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have h_loc_4551 : X₁ + t * hs.U + hs.U ≤ h_arg_3455 := by nlinarith
    have h_mem_1411 : E₁ + t * (10 / S) + 10 / S ≤ h_arg_11610 := by nlinarith
    have h_loc_21913 := h_le_6259 (j + 1) (by omega)
    have h_le_8467 : 0 ≤ Real.log (log_scale_index_2 b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast one_le_log_scale_index hb1 tangent_size_one_of_height_axioms (j + 1))
    have h_le_3717 : weight_integral_bound l ((error_bound_transform K)^[t] e') * Real.log (log_scale_index_2 b q (j + 1)) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_loc_21913 h_le_8467 (by linarith [hs.parameter_pos])]
    have h2 := hs.weight_integral_scale_estimate (q := log_scale_index_2 b q j) (q₀ := log_scale_index_2 b q (j + 1)) h_loc_20222 (h_loc_18716 j (by omega))
      (h_le_6259 j (by omega)) (by linarith) (by linarith) (log_scale_index_succ b q j) h_mem_563
    rw [← Function.iterate_succ_apply' (error_bound_transform K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.weight_log_cost_le h_loc_20222
      push_cast
      linarith
    · push_cast; linarith

end SmoothHomogeneousPresentation

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G L l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G L l b continuous_dbar_norm_sq_sum K)
include hs

theorem exists_uniform_auxiliary_parameters [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : profile_scale_condition l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : PositiveTraceInvolution w ω S l e₀ (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (h_loc_3459 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (integral_polynomial_data_1 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_le_6741 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (h_loc_3752 : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (number_field_polynomial_4 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    PositiveTraceInvolution w ω S l ((error_bound_transform K)^[N] e₀) q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have h_loc_10578 : 0 ≤ hs.U := by
    unfold U; have := hs.parameter_pos; have := hs.ratio_closure_lower_bound; positivity
  have hS1 := hs.one_le_s
  have hS0 : 0 < S := by linarith
  have hb1 := hs.one_le_b
  have tangent_size_one_of_height_axioms : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.log_base_nonneg
  obtain ⟨i, nonnegative_scale_3, eval2_smul_of_is_homogeneous, h_loc_15676⟩ := exists_first_scale_below_fourth_power hb1 tangent_size_one_of_height_axioms hN
  set R := N - i with hR
  have h_mem_710 : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have hlo_118 : (0 : ℝ) ≤ R := by positivity
  have mul_vec_mem_kernel : (0 : ℝ) ≤ i := by positivity
  have h_loc_21394 := hs.prime_measure_scale_estimate he₀ (R := R) h_loc_3459 integral_polynomial_data_1 h_le_6741 h_loc_3752 number_field_polynomial_4 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := log_scale_index_le_modulus hb1 h_loc_15676
  have h_loc_19931 : (1 : ℝ) ≤ log_scale_index_2 b q i := by exact_mod_cast one_le_log_scale_index hb1 tangent_size_one_of_height_axioms i
  have h_le_2269 : Real.log (log_scale_index_2 b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have h_le_985 : b ≤ log_scale_index_2 b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [log_scale_index_zero] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := next_scale_ge_cube (h_loc_15676 j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have h_loc_21307 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_loc_2227 : EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.encoding_size_bounds_const (Nat.le_self_pow (by norm_num) b) (by rw [h_loc_21307]; linarith)
  have h_loc_18463 : EncodingSizeBounds ω S 1 (fun _ : Unit => log_scale_index_2 b q i) := hs.encoding_size_bounds_const h_le_985 (by linarith)
  have hlo_172 : (log_scale_index_2 b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (log_scale_index_2 b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast eval2_smul_of_is_homogeneous.le
    have := hs.fourth_pow_mul_scale_le_sixth
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have h_loc_22977 := he₀.iterate K R
  have hm := measure_bound_le_twice hs.parameter_pos h_loc_22977
  have hm0 := measure_bound_nonneg hs.parameter_pos.le ((error_bound_transform K)^[R] e₀)
  have h_le_3717 : weight_integral_bound l ((error_bound_transform K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm h_loc_3459 (by positivity) (by linarith [hs.parameter_pos])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have h_loc_25118 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have h_loc_25171 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have h_lt_64 : (0 : ℝ) ≤ 2 / S := by positivity
  have h_loc_20222 := hs.encoding_modulus_estimate h_loc_22977 h_loc_2227 h_loc_18463 hlo_172 (by rw [h_loc_21307]; nlinarith [hs.length_mul_scale_le_growth])
    (by linarith) h_loc_21394
  have h_le_6952 : 0 ≤ Real.log (log_scale_index_2 b q i) := Real.log_nonneg h_loc_19931
  have h_le_5938 : Real.log (log_scale_index_2 b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have large_degree : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast eval2_smul_of_is_homogeneous.le) large_degree)
  have h_loc_3226 := hs.weight_integral_estimate h_loc_22977 (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (log_scale_index_2 b q i))
    (by linarith) (by rw [h_loc_21307] at h_le_5938 ⊢; linarith)
  have h_loc_20991 := h_loc_20222.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have nonvanishing_on_closed_ball_of_frequently := hs.exists_uniform_bound_of_induction h_loc_15676 hq h_loc_22977 (h_arg_3455 := X₀ + (2 * N + 1) * hs.U) (h_arg_11610 := E₀ + (12 * N + 2) / S) h_le_6741 h_loc_3752
    (by linarith) (by linarith) h_loc_20991 i le_rfl
  rw [Nat.sub_self] at nonvanishing_on_closed_ball_of_frequently
  have h_loc_3732 : PositiveTraceInvolution w ω S l ((error_bound_transform K)^[i] ((error_bound_transform K)^[R] e₀)) q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := nonvanishing_on_closed_ball_of_frequently
  rw [← Function.iterate_add_apply] at h_loc_3732
  have h_loc_23023 : i + R = N := by omega
  rw [h_loc_23023] at h_loc_3732
  exact h_loc_3732.mono (by linarith) (by linarith)

end SmoothHomogeneousPresentation

end ProjectiveKobayashiChain
end com_125
