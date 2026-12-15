import Mathlib

set_option autoImplicit false
namespace UniformPoints_1.W
def AdicFiberLiftingHypotheses (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem ackermann_iteration_eq_iterate : AdicFiberLiftingHypotheses k j x = (ack k)^[j] x := rfl
theorem adic_iteration_succ : AdicFiberLiftingHypotheses k (j + 1) x = ack k (AdicFiberLiftingHypotheses k j x) := Function.iterate_succ_apply' _ j x
theorem adic_lift_comp_add : AdicFiberLiftingHypotheses k j (AdicFiberLiftingHypotheses k j' x) = AdicFiberLiftingHypotheses k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem le_adic_fiber_bound : x ≤ AdicFiberLiftingHypotheses k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem adic_fiber_bound_mono (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : AdicFiberLiftingHypotheses k j x ≤ AdicFiberLiftingHypotheses k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem lifting_bound_le_ackermann : AdicFiberLiftingHypotheses k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [adic_iteration_succ, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem effective_bound_of_prime_power_window : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem exi_138 (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : AdicFiberLiftingHypotheses 3 3 x ≤ ack k x := lifting_bound_le_ackermann.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans effective_bound_of_prime_power_window))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (effective_bound_of_prime_power_window.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans effective_bound_of_prime_power_window
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans effective_bound_of_prime_power_window)
attribute [irreducible] AdicFiberLiftingHypotheses
abbrev E := AdicFiberLiftingHypotheses 7
abbrev has_normalized_inverse_data (k j x a : ℕ) : Prop := a ≤ AdicFiberLiftingHypotheses k j x
namespace has_normalized_inverse_data
theorem measure_singleton_eq_zero (h : a ≤ x := by omega) : has_normalized_inverse_data k j x a := h.trans le_adic_fiber_bound
theorem mono (h : has_normalized_inverse_data k j x a) (e : j ≤ j' := by norm_num) : has_normalized_inverse_data k j' x a := h.trans (adic_fiber_bound_mono le_rfl e le_rfl)
theorem cont_diff_at_complex_linear_apply (h : C ≤ AdicFiberLiftingHypotheses k' j' a) (ha : has_normalized_inverse_data k j x a) (e : k' ≤ k := by omega) : has_normalized_inverse_data k (j' + j) x C := (h.trans (adic_fiber_bound_mono e le_rfl ha)).trans_eq adic_lift_comp_add
theorem exists_exponential_counting_parameters (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x a := (h.trans (exi_138 e).2).trans_eq adic_iteration_succ.symm
theorem pow (ha : has_normalized_inverse_data k j x a) (hb : has_normalized_inverse_data k j x b) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (exi_138 e).1)).trans_eq adic_iteration_succ.symm
theorem sq_le_sum_norm_pow_sq (h : a ≤ (AdicFiberLiftingHypotheses k j x + 2) * (AdicFiberLiftingHypotheses k j x + 2)) (e : 6 ≤ k) : has_normalized_inverse_data k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (exi_138 e).1))).trans_eq adic_iteration_succ.symm
theorem mul (ha : has_normalized_inverse_data k j x a) (hb : has_normalized_inverse_data k j x b) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x (a * b) := sq_le_sum_norm_pow_sq (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : has_normalized_inverse_data k j x a) (hb : has_normalized_inverse_data k j x b) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x (a + b) := sq_le_sum_norm_pow_sq (by nlinarith) e
theorem resolution_step_of_smooth (ha : has_normalized_inverse_data k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x (a + b) := sq_le_sum_norm_pow_sq (by nlinarith) e
theorem factorial_mem_prime_of_log_norm_bound (ha : has_normalized_inverse_data k j x a) (e : 6 ≤ k := by omega) : has_normalized_inverse_data k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : has_normalized_inverse_data k j x a) (hb : has_normalized_inverse_data k j x b) : has_normalized_inverse_data k j x (max a b) := max_le ha hb
theorem iterated_finite_family_bound (h : C ≤ AdicFiberLiftingHypotheses k b a) (ha : has_normalized_inverse_data (k + 1) j x a) (hb : has_normalized_inverse_data (k + 1) j x b) (e : 5 ≤ k := by omega) : has_normalized_inverse_data (k + 1) (j + 2) x C :=
  (h.trans (lifting_bound_le_ackermann.trans (ack_mono_right _ (add hb ha)))).trans_eq adic_iteration_succ.symm
theorem circle_phase_recursion (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ AdicFiberLiftingHypotheses k j (f i)) (i : ℕ) : has_normalized_inverse_data k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact le_adic_fiber_bound
  | succ i ih => exact (cont_diff_at_complex_linear_apply (h i) ih).mono (le_of_eq (by ring))
end has_normalized_inverse_data
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := has_normalized_inverse_data.mono (j := 3) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) .exists_exponential_counting_parameters))
end UniformPoints_1.W
