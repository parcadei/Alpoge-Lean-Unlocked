module
public import P.EtaleSolutionProductRatio_M76094

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Log_1

def bounded_lattice_pairs_of_mem (x n : ℕ) : Prop := x ≤ 2 ^ n
def Moc_103 (x n : ℕ) : Prop := 2 ^ n ≤ x
def nat_pair_condition (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem nat_pair_condition.up (h : nat_pair_condition x n) : bounded_lattice_pairs_of_mem x n := by
  exact h.le
theorem nat_pair_condition.lo (h : nat_pair_condition x n) : Moc_103 x n := by
  exact h.ge

theorem valuation_subring_le_of_center_le (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem valuation_lt_one_of_tendsto_zero (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem bounded_lattice_pairs_of_mem.mono (hx : bounded_lattice_pairs_of_mem x n) (h : n ≤ m) : bounded_lattice_pairs_of_mem x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Moc_103.mono (hx : Moc_103 x n) (h : m ≤ n) : Moc_103 x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem bounded_lattice_pairs_of_mem.hei_100 (hy : bounded_lattice_pairs_of_mem y n) (h : x ≤ y) : bounded_lattice_pairs_of_mem x n := by
  exact h.trans hy
theorem Moc_103.hei_100 (hx : Moc_103 x n) (h : x ≤ y) : Moc_103 y n := by
  exact hx.trans h

theorem bounded_lattice_pairs_of_mem.exists_bounded_local_ideal_expansion : bounded_lattice_pairs_of_mem 0 0 := by
  exact Nat.zero_le _
theorem bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer : bounded_lattice_pairs_of_mem 1 0 := by
  exact le_rfl
theorem bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds : bounded_lattice_pairs_of_mem 2 1 := by
  exact le_rfl
theorem bounded_lattice_pairs_of_mem.bounded_projection_nat_cast (n : ℕ) : bounded_lattice_pairs_of_mem (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem bounded_lattice_pairs_of_mem.lie_factor_iso_scale (n : ℕ) : bounded_lattice_pairs_of_mem (2 ^ n) n := by
  exact le_rfl
theorem bounded_lattice_pairs_of_mem.add (hx : bounded_lattice_pairs_of_mem x n) (hy : bounded_lattice_pairs_of_mem y m) : bounded_lattice_pairs_of_mem (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold bounded_lattice_pairs_of_mem at *
  rw [pow_succ]
  omega
theorem bounded_lattice_pairs_of_mem.mul (hx : bounded_lattice_pairs_of_mem x n) (hy : bounded_lattice_pairs_of_mem y m) : bounded_lattice_pairs_of_mem (x * y) (n + m) := by
  rw [bounded_lattice_pairs_of_mem, pow_add]
  exact Nat.mul_le_mul hx hy
theorem bounded_lattice_pairs_of_mem.pow (hx : bounded_lattice_pairs_of_mem x n) (k : ℕ) : bounded_lattice_pairs_of_mem (x ^ k) (k * n) := by
  rw [bounded_lattice_pairs_of_mem, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem bounded_lattice_pairs_of_mem.hol_100 (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) : bounded_lattice_pairs_of_mem (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [bounded_lattice_pairs_of_mem]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem bounded_lattice_pairs_of_mem.derivation_bound_of_gauss_valuation (hx : bounded_lattice_pairs_of_mem x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem bounded_lattice_pairs_of_mem.eta_100 (hx : bounded_lattice_pairs_of_mem x n) (hn : bounded_lattice_pairs_of_mem (n + 1) m) : bounded_lattice_pairs_of_mem (eta_100 x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.derivation_bound_of_gauss_valuation).trans hn
  rw [bounded_lattice_pairs_of_mem, Ari_102.PolynomialEliminationData.eta_100, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem Moc_103.witt_size_bound_of_pos_imp (h : 1 ≤ x) : Moc_103 x 0 := by
  exact h
theorem Moc_103.localized_indicator_weight_sub_eq (h : Moc_103 x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem Moc_103.lie_factor_iso_scale (n : ℕ) : Moc_103 (2 ^ n) n := by
  exact le_rfl
theorem Moc_103.mul (hx : Moc_103 x n) (hy : Moc_103 y m) : Moc_103 (x * y) (n + m) := by
  rw [Moc_103, pow_add]
  exact Nat.mul_le_mul hx hy
theorem Moc_103.pow (hx : Moc_103 x n) (k : ℕ) : Moc_103 (x ^ k) (k * n) := by
  rw [Moc_103, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem Moc_103.hol_100 (hx : Moc_103 x n) (hy : bounded_lattice_pairs_of_mem y m) (h0 : 0 < y) (h : m ≤ n) : Moc_103 (x / y) (n - m) := by
  rw [Moc_103, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem Moc_103.eta_100 (x : ℕ) : Moc_103 (eta_100 x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_right (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem add_max_left (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem mul_max_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "h_arg_9021" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply nat_pair_condition.up; assumption) | exact bounded_lattice_pairs_of_mem.exists_bounded_local_ideal_expansion | exact bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer | exact bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds | exact bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _
  | apply bounded_lattice_pairs_of_mem.add | apply bounded_lattice_pairs_of_mem.mul | exact bounded_lattice_pairs_of_mem.lie_factor_iso_scale _ | apply bounded_lattice_pairs_of_mem.pow | (apply bounded_lattice_pairs_of_mem.hol_100; on_goal 2 => assumption))
macro "h_arg_12907" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply nat_pair_condition.lo; assumption) | apply Moc_103.mul | exact Moc_103.lie_factor_iso_scale _ | apply Moc_103.pow)

end Ari_102.PolynomialEliminationData.Log_1
