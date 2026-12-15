import P.DerivationFinsetProd_M31363

set_option autoImplicit false
namespace PolynomialMethods.NumberFieldPolynomials_5
variable {R a b j k : ℕ}
theorem optional_place_transition (x : ℕ) : x ^ x ≤ ack 6 x := by
  have t : ∀ y, 2 ^ y ≤ ack 3 y := fun y => by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
  have s : x * x ≤ ack 3 x := by
    have : x * x ≤ 2 * 2 ^ x := by
      induction x with
      | zero => simp
      | succ x h => have := @Nat.lt_two_pow_self x; rw [pow_succ]; nlinarith
    have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  exact ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le x).trans_eq (pow_mul ..).symm).trans ((t _).trans ((ack_mono_right 3 s).trans
    ((ack_ack_lt_ack_max_add_two 3 3 x).le.trans (ack_mono_left x (by decide)))))
theorem iterate_bound_succ : A (j + 1) R = ack 6 (A j R) := Function.iterate_succ_apply' ..
theorem iterate_bound_add : A j (A k R) = A (j + k) R := (Function.iterate_add_apply ..).symm
theorem level_bound_mono (h : j ≤ k) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem polynomial_sum_range_bound (h : a ≤ R) : a ≤ A j R := h.trans (level_bound_mono (j := 0) j.zero_le)
theorem up (h : a ≤ A j R) (e : j ≤ k := by decide) : a ≤ A k R := h.trans (level_bound_mono e)
variable (B : ContainsSpecialLinear_1 R)
include B
theorem exi_138 : ContainsSpecialLinear_1 (A j R) := polynomial_sum_range_bound B
theorem algebraic_relation_of_cofinite_specializations (h : a ≤ 65536) : a ≤ A j R := polynomial_sum_range_bound (h.trans B)
theorem exists_uniform_valuation_bound_of_is_algebraic (p : a ≤ A j R) (q : b ≤ A j R) : a ^ b ≤ A (j + 1) R :=
  ((Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (algebraic_relation_of_cofinite_specializations B (by decide)) q)).trans (iterate_bound_succ ▸ optional_place_transition _)
theorem exists_bounded_conjugate_cocharacter (p : a ≤ A j R) (q : b ≤ A j R) : a * b ≤ A (j + 1) R :=
  ((Nat.mul_le_mul p q).trans_eq (sq _).symm).trans (exists_uniform_valuation_bound_of_is_algebraic B le_rfl (algebraic_relation_of_cofinite_specializations B (by decide)))
theorem ad (p : a ≤ A j R) (q : b ≤ A j R) : a + b ≤ A (j + 1) R :=
  ((Nat.add_le_add p q).trans_eq (two_mul _).symm).trans (exists_bounded_conjugate_cocharacter B (algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl)
theorem trace_mul_nilpotent_eq_zero (p : a ≤ A j R) : a.factorial ≤ A (j + 1) R := (Nat.factorial_le_pow a).trans (exists_uniform_valuation_bound_of_is_algebraic B p p)
omit B in
theorem auxiliary_value_le_iteration_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : j ≤ 882) : A j (F R) ≤ mem_succ_of_bounded_iteration F R := by
  have : ∀ i x, A (9 * i) x ≤ F^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]; exact (g.le _).trans (g.mono (h x))
  exact (level_bound_mono h).trans (this 98 _)
end PolynomialMethods.NumberFieldPolynomials_5
