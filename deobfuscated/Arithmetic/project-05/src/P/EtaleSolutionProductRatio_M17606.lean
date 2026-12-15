module

public import P.EtaleSolutionProductRatio_M76094

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Log_1

def bounded_lattice_pairs_of_mem (x n : ℕ) : Prop := x ≤ 2 ^ n
def Moc_103 (x n : ℕ) : Prop := 2 ^ n ≤ x
def nat_pair_condition (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem nat_pair_condition.up (h : nat_pair_condition x n) : bounded_lattice_pairs_of_mem x n := le_of_eq h
theorem nat_pair_condition.lo (h : nat_pair_condition x n) : Moc_103 x n := ge_of_eq h

theorem valuation_subring_le_of_center_le (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem valuation_lt_one_of_tendsto_zero (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem bounded_lattice_pairs_of_mem.mono (hx : bounded_lattice_pairs_of_mem x n) (h : n ≤ m) : bounded_lattice_pairs_of_mem x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Moc_103.mono (hx : Moc_103 x n) (h : m ≤ n) : Moc_103 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem bounded_lattice_pairs_of_mem.hei_100 (hy : bounded_lattice_pairs_of_mem y n) (h : x ≤ y) : bounded_lattice_pairs_of_mem x n := h.trans hy
theorem Moc_103.hei_100 (hx : Moc_103 x n) (h : x ≤ y) : Moc_103 y n := hx.trans h

theorem bounded_lattice_pairs_of_mem.exists_bounded_local_ideal_expansion : bounded_lattice_pairs_of_mem 0 0 := Nat.zero_le _
theorem bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer : bounded_lattice_pairs_of_mem 1 0 := le_rfl
theorem bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds : bounded_lattice_pairs_of_mem 2 1 := le_rfl
theorem bounded_lattice_pairs_of_mem.bounded_projection_nat_cast (n : ℕ) : bounded_lattice_pairs_of_mem (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem bounded_lattice_pairs_of_mem.lie_factor_iso_scale (n : ℕ) : bounded_lattice_pairs_of_mem (2 ^ n) n := le_rfl
theorem bounded_lattice_pairs_of_mem.add (hx : bounded_lattice_pairs_of_mem x n) (hy : bounded_lattice_pairs_of_mem y m) : bounded_lattice_pairs_of_mem (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold bounded_lattice_pairs_of_mem at *
  omega
theorem bounded_lattice_pairs_of_mem.mul (hx : bounded_lattice_pairs_of_mem x n) (hy : bounded_lattice_pairs_of_mem y m) : bounded_lattice_pairs_of_mem (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem bounded_lattice_pairs_of_mem.pow (hx : bounded_lattice_pairs_of_mem x n) (k : ℕ) : bounded_lattice_pairs_of_mem (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem bounded_lattice_pairs_of_mem.hol_100 (hx : bounded_lattice_pairs_of_mem x n) (hy : Moc_103 y m) : bounded_lattice_pairs_of_mem (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem bounded_lattice_pairs_of_mem.derivation_bound_of_gauss_valuation (hx : bounded_lattice_pairs_of_mem x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem bounded_lattice_pairs_of_mem.eta_100 (hx : bounded_lattice_pairs_of_mem x n) (hn : bounded_lattice_pairs_of_mem (n + 1) m) : bounded_lattice_pairs_of_mem (eta_100 x) (3 * m) :=
  (hn.hei_100 (Nat.succ_le_succ hx.derivation_bound_of_gauss_valuation)).pow 3

theorem Moc_103.witt_size_bound_of_pos_imp (h : 1 ≤ x) : Moc_103 x 0 := h
theorem Moc_103.localized_indicator_weight_sub_eq (h : Moc_103 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem Moc_103.lie_factor_iso_scale (n : ℕ) : Moc_103 (2 ^ n) n := le_rfl
theorem Moc_103.mul (hx : Moc_103 x n) (hy : Moc_103 y m) : Moc_103 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem Moc_103.pow (hx : Moc_103 x n) (k : ℕ) : Moc_103 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem Moc_103.hol_100 (hx : Moc_103 x n) (hy : bounded_lattice_pairs_of_mem y m) (h0 : 0 < y) (h : m ≤ n) : Moc_103 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem Moc_103.eta_100 (x : ℕ) : Moc_103 (eta_100 x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_right (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem add_max_left (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem mul_max_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "h_arg_9021" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply nat_pair_condition.up; assumption) | exact bounded_lattice_pairs_of_mem.exists_bounded_local_ideal_expansion | exact bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer | exact bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds | exact bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _
  | apply bounded_lattice_pairs_of_mem.add | apply bounded_lattice_pairs_of_mem.mul | exact bounded_lattice_pairs_of_mem.lie_factor_iso_scale _ | apply bounded_lattice_pairs_of_mem.pow | (apply bounded_lattice_pairs_of_mem.hol_100; on_goal 2 => assumption))
macro "h_arg_12907" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply nat_pair_condition.lo; assumption) | apply Moc_103.mul | exact Moc_103.lie_factor_iso_scale _ | apply Moc_103.pow)

end Ari_102.PolynomialEliminationData.Log_1
