import P.ModelLiftingPrinciples_M15797

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MonotoneIteration

private theorem add_two_le_ex (s : ℕ) : s + 2 ≤ ex s := by
  unfold ex
  exact Nat.le_self_pow (by omega) _

private theorem genus_bound_monotone : Monotone ex := by
  intro s s' h
  unfold ex
  calc (s + 2) ^ (s + 2) ≤ (s' + 2) ^ (s + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s' + 2) ^ (s' + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem maj_100 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := add_two_le_ex (ex^[n] s); omega)

theorem iterate_mono_of_prime_power_window (n : ℕ) {s s' : ℕ} (h : s ≤ s') : ex^[n] s ≤ ex^[n] s' :=
  genus_bound_monotone.iterate n h

theorem pow_le_iterate_succ_2 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a ^ b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  calc a ^ b ≤ (ex^[n] s + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (ex^[n] s + 2) ^ (ex^[n] s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mul_le_next_iterate_1 {a b n s : ℕ} (ha : a ≤ ex^[n] s) (hb : b ≤ ex^[n] s) : a * b ≤ ex^[n + 1] s := by
  rw [Function.iterate_succ_apply']
  unfold ex
  set x := ex^[n] s
  calc a * b ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem le_first_iterate_of_le_four (g : ℕ) : small g ≤ ex^[5] g := by
  have h1 : 4 * g + 2 ≤ ex^[1] g := by
    show 4 * g + 2 ≤ ex g
    unfold ex
    calc 4 * g + 2 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := mul_le_next_iterate_1 h1 h1
  have h3 := mul_le_next_iterate_1 h2 h2
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = (4 * g + 2) * (4 * g + 2) * ((4 * g + 2) * (4 * g + 2)) := by ring
      _ ≤ _ := h3
  have h5 := pow_le_iterate_succ_2 h4 h4
  unfold small
  exact (Nat.factorial_le_pow _).trans (h5.trans (maj_100 (by omega) g))

theorem quartic_le_triple_iterate {g : ℕ} (hg : 0 < g) : 10000 * g ^ 4 ≤ ex^[3] g := by
  have h1 : 10 * g ≤ ex^[1] g := by
    show 10 * g ≤ ex g
    unfold ex
    calc 10 * g ≤ (g + 2) ^ 3 := by
          have e : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := mul_le_next_iterate_1 h1 h1
  have h3 := mul_le_next_iterate_1 h2 h2
  calc 10000 * g ^ 4 = 10 * g * (10 * g) * (10 * g * (10 * g)) := by ring
    _ ≤ _ := h3

theorem iterate_le_geometric_bound {g n : ℕ} (hg : 0 < g) (hn : n ≤ 10000 * g ^ 4) : ex^[n] g ≤ geometric_bound_le_ack g := by
  unfold geometric_bound_le_ack
  exact maj_100 (hn.trans ((quartic_le_triple_iterate hg).trans (maj_100 (by omega) g))) g

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MonotoneIteration
