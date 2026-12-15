import P.IntegralFieldRealization_M06259

set_option autoImplicit false
namespace ArithmeticAlgebra
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration derivation_finset_prod is_dependent_over_set)
open PolynomialMatrix_4 (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem refinement_le_ack_four (k x : ℕ) : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images]; omega
theorem iteration_le_ack_five (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (refinement_le_ack_four _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem exponential_bound_le_ackermann (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((iteration_le_ack_five _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem stage_bound_mono_1 (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem dependent_mono_1 {z : ℂ} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : GradedFractionGenerators F)
include g
theorem lt_growth_function (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((stage_bound_mono_1 (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem iterate_le_iterate_of_le_1 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (lt_growth_function g x).le) h R
theorem map_le_succ_iterate (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem special_linear_of_iterate (b : ContainsSpecialLinear_1 R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((exponential_bound_le_ackermann (by omega) (by omega)).trans (stage_bound_mono_1 (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (map_le_succ_iterate g h)
theorem iterate_mono_3 (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (map_le_succ_iterate g ih)
theorem iterate_le_successor_bound (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration F) R := by
  rw [PolynomialMethods.derivation_finset_prod, mem_succ_of_bounded_iteration, ← Function.iterate_mul]
  exact iterate_le_iterate_of_le_1 g (h.trans (Nat.mul_le_mul_left _ ((lt_growth_function g R).trans_le (iterate_le_iterate_of_le_1 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem graded_generators_iterate : GradedFractionGenerators (mem_succ_of_bounded_iteration F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (iterate_le_iterate_of_le_1 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem graded_generators_derivation_prod : GradedFractionGenerators (PolynomialMethods.derivation_finset_prod F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (iterate_le_iterate_of_le_1 g (g.mono h) _),
  fun R => (g.le R).trans (iterate_le_iterate_of_le_1 (m := 1) g (Nat.zero_lt_of_lt (lt_growth_function g R)) R)⟩
end ArithmeticAlgebra
