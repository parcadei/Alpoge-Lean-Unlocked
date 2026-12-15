import P.ExistsUniversalChartOverlap_M42243

namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open w_arith.witt_homogeneous_certificate

private theorem le_scaled_span (e : ℕ → ℕ) (n : ℕ) : n ≤ scaled_span_pow_mul_mem e n := by
  unfold scaled_span_pow_mul_mem
  omega

private theorem local_coordinate_height_le_succ (e : ℕ → ℕ) (U j : ℕ) : local_coordinate_height e U j ≤ local_coordinate_height e U (j + 1) := by
  unfold local_coordinate_height
  rw [Function.iterate_succ_apply']
  exact le_scaled_span e _

private theorem local_coordinate_height_monotone (e : ℕ → ℕ) (U : ℕ) : Monotone (local_coordinate_height e U) :=
  monotone_nat_of_le_succ (local_coordinate_height_le_succ e U)

private theorem le_local_coordinate_height (e : ℕ → ℕ) (U j : ℕ) : U ≤ local_coordinate_height e U j := by
  have h := local_coordinate_height_monotone e U (Nat.zero_le j)
  simpa [local_coordinate_height] using h

private theorem polynomial_bound_mono_11 {a b : ℕ} (h : a ≤ b) : fiber_polynomial_size_bound a ≤ fiber_polynomial_size_bound b := by
  unfold fiber_polynomial_size_bound
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem kernel_generator_bound (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ unary_polynomial_degree_bound_1 n) :
    B (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) d ≤ lift e B n d := by
  unfold lift degree_bound_of_unary_and_binary_functions
  exact Finset.le_sup (f := fun j => B (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) d) (Finset.mem_range.2 (by omega))

private theorem add_three_le_polynomial_degree_bound (n : ℕ) : n + 3 ≤ unary_polynomial_degree_bound_1 n := by
  unfold unary_polynomial_degree_bound_1
  omega

theorem exists_algebraic_point : has_algebraic_point :=
  ⟨le_local_coordinate_height, fun e U _ _ h => local_coordinate_height_monotone e U h, fun _ _ h => polynomial_bound_mono_11 h, kernel_generator_bound,
    add_three_le_polynomial_degree_bound⟩

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
