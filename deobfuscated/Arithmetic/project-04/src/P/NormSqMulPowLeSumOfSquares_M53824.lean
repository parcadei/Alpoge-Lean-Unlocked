import P.ContDiffAtComplexLinearApply_M90400
set_option autoImplicit false

namespace UniformPoints_1.MatrixIndex.W
open UniformPoints_1.W

theorem specializes_of_normalized_monomials {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (entrywise_finite_place_sum : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ AdicFiberLiftingHypotheses 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : has_normalized_inverse_data 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : has_normalized_inverse_data 7 (100 ^ 8) (n + M n) (M n) := has_normalized_inverse_data.measure_singleton_eq_zero (Nat.le_add_left _ _)
  have h3 : has_normalized_inverse_data 7 (100 ^ 8 + 1) (n + M n) n := has_normalized_inverse_data.measure_singleton_eq_zero (Nat.le_add_right _ _)
  have h4 : has_normalized_inverse_data 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.add h3 (has_normalized_inverse_data.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [entrywise_finite_place_sum]; ring
    _ ≤ AdicFiberLiftingHypotheses 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ AdicFiberLiftingHypotheses 7 (100 ^ 8 + 3) (n + M n) := adic_fiber_bound_mono le_rfl (by norm_num) le_rfl

theorem ack_lower_bound : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (exi_138 (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (exi_138 (k := 7) (by norm_num)).1

theorem exi_104 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (entrywise_finite_place_sum : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, AdicFiberLiftingHypotheses 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := specializes_of_normalized_monomials fb entrywise_finite_place_sum 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc AdicFiberLiftingHypotheses 7 8 (0 + 1 + M (0 + 1)) ≤ AdicFiberLiftingHypotheses 7 8 (AdicFiberLiftingHypotheses 7 (100 ^ 8 + 3) (0 + 1)) := adic_fiber_bound_mono le_rfl le_rfl s
      _ = AdicFiberLiftingHypotheses 7 (8 + (100 ^ 8 + 3)) (0 + 1) := adic_lift_comp_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := lifting_bound_le_ackermann
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [ack_lower_bound])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := specializes_of_normalized_monomials fb entrywise_finite_place_sum (n + 1)
    have t : has_normalized_inverse_data 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := has_normalized_inverse_data.pow (has_normalized_inverse_data.exists_exponential_counting_parameters (j := 0)) (has_normalized_inverse_data.exists_exponential_counting_parameters (j := 0))
    have u : has_normalized_inverse_data 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      has_normalized_inverse_data.add (has_normalized_inverse_data.add t (has_normalized_inverse_data.measure_singleton_eq_zero le_rfl)) (has_normalized_inverse_data.exists_exponential_counting_parameters (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ AdicFiberLiftingHypotheses 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ AdicFiberLiftingHypotheses 7 8 (n + 1 + M (n + 1)) := has_normalized_inverse_data.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc AdicFiberLiftingHypotheses 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ AdicFiberLiftingHypotheses 7 8 (AdicFiberLiftingHypotheses 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := adic_fiber_bound_mono le_rfl le_rfl s
      _ = AdicFiberLiftingHypotheses 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := adic_lift_comp_add
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := lifting_bound_le_ackermann
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem norm_sq_mul_pow_le_sum_of_squares {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (entrywise_finite_place_sum : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : has_normalized_inverse_data 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := has_normalized_inverse_data.mono (has_normalized_inverse_data.resolution_step_of_smooth (j := 0) (has_normalized_inverse_data.measure_singleton_eq_zero (Nat.le_add_right _ _))) (by norm_num)
  have b : has_normalized_inverse_data 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := has_normalized_inverse_data.resolution_step_of_smooth (j := 0) (has_normalized_inverse_data.measure_singleton_eq_zero (Nat.le_add_left _ _))
  have h : has_normalized_inverse_data 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := has_normalized_inverse_data.mul a (has_normalized_inverse_data.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ AdicFiberLiftingHypotheses 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ AdicFiberLiftingHypotheses 7 8 (n + 1 + M (n + 1)) := adic_fiber_bound_mono le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := exi_104 fb M0 entrywise_finite_place_sum n
end UniformPoints_1.MatrixIndex.W
