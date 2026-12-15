import P.ModelLiftingPrinciples_M15797

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MonotoneIndex

theorem exceptional_mono_2 : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem succ_succ_sq_le_ex (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem growth_dominates_twice_plus_one (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := succ_succ_sq_le_ex n
  nlinarith

theorem monotone_iterate_ex_1 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := growth_dominates_twice_plus_one (ex^[k] g)
  omega

def degree_weierstrass_height_bound (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem iterate_majorant_sq_le (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := succ_succ_sq_le_ex g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := succ_succ_sq_le_ex _
  exact h2.trans (monotone_iterate_ex_1 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem double_exp_le_weierstrass_height (g : ℕ) : ex (ex (4 * g)) ≤ degree_weierstrass_height_bound g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := iterate_majorant_sq_le g
    nlinarith
  unfold degree_weierstrass_height_bound
  have := exceptional_mono_2 (exceptional_mono_2 h)
  omega

theorem quadratic_le_ex {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem iterate_succ_apply_2 (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem two_le_ex (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem factorial_le_ex (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem linear_le_iterated_exp {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [iterate_succ_apply_2]; exact growth_dominates_twice_plus_one g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [iterate_succ_apply_2 g 1]; exact quadratic_le_ex (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [iterate_succ_apply_2 g 2]; exact quadratic_le_ex (by nlinarith)
  have h_loc_102 : ex^[3] g ≤ ex^[9] g := monotone_iterate_ex_1 g (by norm_num)
  nlinarith

theorem iterate_le_geometric_bound_1 {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ geometric_bound_le_ack g := by
  unfold geometric_bound_le_ack
  exact monotone_iterate_ex_1 g (hk.trans (linear_le_iterated_exp hg))

theorem weierstrass_height_le_iterate (g : ℕ) :
    2 * degree_weierstrass_height_bound g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold degree_weierstrass_height_bound
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_succ_apply_2, iterate_succ_apply_2]
  rw [e2, iterate_succ_apply_2 g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [iterate_succ_apply_2 g (20 * (9 * g + 3) + 1)]; exact two_le_ex _
  have := quadratic_le_ex hm
  nlinarith

theorem weierstrass_expression_le_geometric_bound {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * degree_weierstrass_height_bound g + 1)) ≤ geometric_bound_le_ack g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := weierstrass_height_le_iterate g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (iterate_majorant_sq_le g).trans (monotone_iterate_ex_1 g (by omega))
  have par_101 : 2 ≤ m := by rw [hm]; exact iterate_succ_apply_2 g _ ▸ two_le_ex _
  have exists_square_parameter_configuration : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [iterate_succ_apply_2]; exact quadratic_le_ex par_101
  have height_bound_prod : (4 * g + 2) ^ 2 * (2 * degree_weierstrass_height_bound g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * degree_weierstrass_height_bound g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := exists_square_parameter_configuration
    _ ≤ geometric_bound_le_ack g := iterate_le_geometric_bound_1 hg (by omega)

theorem exponential_product_le_geometric_bound {g : ℕ} (hg : 0 < g) : (ex (degree_weierstrass_height_bound g) + 2) * (small g + 1) ≤ geometric_bound_le_ack g := by
  have submodule_independence := weierstrass_height_le_iterate g
  set k := 20 * (9 * g + 3) with hk
  have hB : degree_weierstrass_height_bound g ≤ ex^[k + 3] g := by omega
  have h_le_1570 : ex (degree_weierstrass_height_bound g) ≤ ex^[k + 4] g := by
    rw [iterate_succ_apply_2]; exact exceptional_mono_2 hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', iterate_succ_apply_2]; exact two_le_ex _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := iterate_majorant_sq_le g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [iterate_succ_apply_2]
    have := quadratic_le_ex hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have h_loc_18716 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := factorial_le_ex _
      _ ≤ ex (ex^[k + 1] g) := exceptional_mono_2 h4
      _ = ex^[k + 2] g := (iterate_succ_apply_2 g (k + 1)).symm
      _ ≤ ex^[k + 4] g := monotone_iterate_ex_1 g (by omega)
  set m := ex^[k + 4] g with hm
  have par_101 : 2 ≤ m := by rw [hm]; exact iterate_succ_apply_2 g _ ▸ two_le_ex _
  have exists_square_parameter_configuration : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [iterate_succ_apply_2]; exact quadratic_le_ex par_101
  have height_bound_prod : (ex (degree_weierstrass_height_bound g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (degree_weierstrass_height_bound g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := exists_square_parameter_configuration
    _ ≤ geometric_bound_le_ack g := iterate_le_geometric_bound_1 hg (by omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MonotoneIndex
