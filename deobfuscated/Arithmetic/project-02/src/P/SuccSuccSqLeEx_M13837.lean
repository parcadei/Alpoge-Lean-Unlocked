import P.ModelLiftingPrinciples_M15797

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.NatArithmetic_1

theorem add_two_le_ex (s : ℕ) : s + 2 ≤ ex s :=
  Nat.le_self_pow (by omega) (s + 2)

private theorem succ_succ_sq_le_ex (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem growth_dominates_twice_plus_one (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := succ_succ_sq_le_ex s
  nlinarith

private theorem linear_le_ex (s : ℕ) : 4 * s + 4 ≤ ex s := by
  have := succ_succ_sq_le_ex s
  nlinarith

theorem exceptional_mono_2 : Monotone ex := by
  intro a b hab
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem strict_mono_iterate_ex (g : ℕ) : StrictMono fun k => ex^[k] g := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := add_two_le_ex (ex^[k] g)
  omega

theorem monotone_iterate_ex_1 (g : ℕ) : Monotone fun k => ex^[k] g :=
  (strict_mono_iterate_ex g).monotone

theorem linear_pow_add_le_iterate_ex (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : (4 * g + 2) ^ 8 + 2 ≤ ex^[k] g := by
  refine le_trans ?_ (monotone_iterate_ex_1 g hk)
  show (4 * g + 2) ^ 8 + 2 ≤ ex (ex g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  set x := ex g with hx
  have h_loc_8971 : 27 ≤ x := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * g + 1 ≤ x := by
    have := succ_succ_sq_le_ex g
    nlinarith
  have h1 : (4 * g + 3) ^ 9 ≤ (x + 2) ^ (x + 2) := by
    calc (4 * g + 3) ^ 9 ≤ (x + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (4 * g + 2) ^ 8 + 2 ≤ (4 * g + 3) ^ 9 := by
    have e1 : (4 * g + 2) ^ 8 ≤ (4 * g + 3) ^ 8 := Nat.pow_le_pow_left (by omega) _
    have e2 : (4 * g + 3) ^ 9 = (4 * g + 3) ^ 8 * (4 * g + 3) := pow_succ _ _
    have spe_100 : 1 ≤ (4 * g + 3) ^ 8 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact h2.trans h1

theorem small_bound_le_pow_iterate (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 * small g + 1 ≤ 2 ^ ex^[k] g := by
  set n := (4 * g + 2) ^ 4 with hn
  have hs : small g ≤ 2 ^ (n * n) := by
    calc small g = n.factorial := rfl
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hnn : n * n + 2 ≤ ex^[k] g := by
    have := linear_pow_add_le_iterate_ex g hk
    have e : n * n = (4 * g + 2) ^ 8 := by rw [hn, ← pow_add]
    omega
  have h1 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
  calc 2 * small g + 1 ≤ 2 ^ (n * n + 2) := by rw [pow_add]; omega
    _ ≤ 2 ^ ex^[k] g := Nat.pow_le_pow_right (by omega) hnn

theorem iterate_ex_lt_geometric_bound {g k : ℕ} (hk : k ≤ 110 * g + 70) : ex^[k] g < geometric_bound_le_ack g := by
  have h4 : 256 * g + 340 ≤ ex^[4] g := by
    have a1 := linear_le_ex g
    have a2 := linear_le_ex (ex g)
    have a3 := linear_le_ex (ex (ex g))
    have le_one_sub_inv_mul := linear_le_ex (ex (ex (ex g)))
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    omega
  have h_loc_102 : ex^[4] g ≤ ex^[9] g := monotone_iterate_ex_1 g (by norm_num)
  exact strict_mono_iterate_ex g (show k < ex^[9] g by omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.NatArithmetic_1
