module
public import P.AuxiliaryParameterLeQuarter_M88918
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace com_125.RealMeasure_1.ArithmeticHypotheses

theorem weighted_sequence_recurrence {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    exists_aeval_compatible_specialization 1 0 om i = (weighted_sequence_term 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ weighted_sequence_term 1 om i := by
    cases i with
    | zero => rw [weighted_sequence_zero]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [weighted_sequence_succ]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [exists_aeval_compatible_specialization, function_adjusted_bound, adjusted_scale_bound, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def auxiliary_difference (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => exists_uniform_auxiliary_parameters 1 0 N k - exists_uniform_auxiliary_parameters 1 0 N (k + 1)

theorem walk_weight_nonneg (N k : ℕ) : 0 ≤ auxiliary_difference N k := by
  cases k with
  | zero => simp [auxiliary_difference]
  | succ k => exact sub_nonneg.2 (auxiliary_parameters_antitone le_rfl N (Nat.le_succ k))

theorem walk_weight_recurrence (N k : ℕ) :
    auxiliary_difference (N + 1) (k + 1) = (auxiliary_difference N k + 2 * auxiliary_difference N (k + 1) + auxiliary_difference N (k + 1 + 1)) / 4 := by
  have hn := auxiliary_parameter_nonneg 1 0 N
  simp only [auxiliary_difference, auxiliary_parameters_succ]
  rw [weighted_sequence_recurrence hn, weighted_sequence_recurrence hn, weighted_sequence_succ]
  cases k with
  | zero => simp only [auxiliary_difference, weighted_sequence_zero]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [auxiliary_difference, weighted_sequence_succ]; ring

def ring_scale_factor (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def normalization_factor (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def power_growth_scale_1 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - ring_scale_factor L ^ N * normalization_factor L k / ((L : ℝ) + 1)

theorem ring_weight_nonneg (L : ℕ) : 0 ≤ ring_scale_factor L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [ring_scale_factor, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem quadratic_weight_nonneg {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ normalization_factor L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem four_mul_weight_le_sq (L k : ℕ) : 4 * normalization_factor L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [normalization_factor]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem barrier_second_difference (L k : ℕ) : normalization_factor L k + 2 * normalization_factor L (k + 1) + normalization_factor L (k + 1 + 1) = 4 * normalization_factor L (k + 1) - 2 := by
  simp only [normalization_factor]; push_cast; ring

theorem barrier_decay_step (L N k : ℕ) : ring_scale_factor L ^ N * (normalization_factor L (k + 1) - 1 / 2) ≤ ring_scale_factor L ^ (N + 1) * normalization_factor L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * normalization_factor L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [four_mul_weight_le_sq L (k + 1)]
  have hr : ring_scale_factor L * normalization_factor L (k + 1) = normalization_factor L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * normalization_factor L (k + 1) := by
    unfold ring_scale_factor; ring
  have hp := pow_nonneg (ring_weight_nonneg L) N
  calc ring_scale_factor L ^ N * (normalization_factor L (k + 1) - 1 / 2) ≤ ring_scale_factor L ^ N * (ring_scale_factor L * normalization_factor L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = ring_scale_factor L ^ (N + 1) * normalization_factor L (k + 1) := by rw [pow_succ]; ring

theorem barrier_le_walk_weight (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : power_growth_scale_1 L N k ≤ auxiliary_difference N k := by
  have h_lt_325 : (0 : ℝ) < L := by exact_mod_cast hL
  have coefficient_norm_4 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (quadratic_weight_nonneg hk) coefficient_norm_4.le
      simp only [power_growth_scale_1, auxiliary_difference, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ normalization_factor L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ coefficient_norm_4, one_sub_div h_lt_325.ne', div_mul_eq_mul_div, div_le_iff₀ h_lt_325]
        simp only [normalization_factor]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) h_lt_325.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : auxiliary_difference 0 (k + 1) = 0 := by simp [auxiliary_difference, auxiliary_parameter_zero]
      rw [hg]
      simp only [power_growth_scale_1, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (ring_weight_nonneg L) (N + 1)) (quadratic_weight_nonneg (Nat.zero_le (L + 1))))
        coefficient_norm_4.le
      simp only [power_growth_scale_1, auxiliary_difference, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with h_le_3510 | h_le_3510
      · have i0 := ih k (by omega)
        have ist_101 := ih (k + 1) (by omega)
        have ite_101 := ih (k + 1 + 1) (by omega)
        have avg : (power_growth_scale_1 L N k + 2 * power_growth_scale_1 L N (k + 1) + power_growth_scale_1 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - ring_scale_factor L ^ N * (normalization_factor L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := barrier_second_difference L k
          simp only [power_growth_scale_1]
          push_cast
          linear_combination (-(ring_scale_factor L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (barrier_decay_step L N k) coefficient_norm_4.le
        rw [walk_weight_recurrence]
        simp only [power_growth_scale_1]
        linarith
      · have h_loc_3674 : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) h_le_3510
        have hw : normalization_factor L (k + 1) = 0 := by simp only [normalization_factor]; push_cast; rw [h_loc_3674]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ h_lt_325]; push_cast; linarith
        have := walk_weight_nonneg (N + 1) (k        + 1)
        simp only [power_growth_scale_1, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem cubic_time_decay_le_one (L : ℕ) : ring_scale_factor L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : ring_scale_factor L = 1 - x := rfl
  have h_le_3333 : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have first_period_eq : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have h_loc_14735 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have height_bound_prod : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [h_le_3333]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h_loc_14735 (pow_nonneg (by linarith) _)
    _ ≤ 1 := height_bound_prod

theorem half_le_auxiliary_parameter_difference (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i - exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := barrier_le_walk_weight (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : auxiliary_difference ((4 * j + 2) ^ 3) (i + 1) = exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i - exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [power_growth_scale_1]
  have hb := cubic_time_decay_le_one (4 * j)
  have hp := pow_nonneg (ring_weight_nonneg (4 * j)) ((4 * j + 2) ^ 3)
  have hw := four_mul_weight_le_sq (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := ring_scale_factor (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := normalization_factor (4 * j) (i + 1) with h_arg_5646
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end com_125.RealMeasure_1.ArithmeticHypotheses
