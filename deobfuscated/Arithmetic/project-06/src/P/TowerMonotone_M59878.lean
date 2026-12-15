import P.PolynomialLogHeightBound_M33156

namespace w_arith.FieldPointFunctor.ArithmeticDegree
open w_arith.V w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 (tower_1)

private theorem pow_le_two_pow_mul_1 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem power_bound_le_double_tower (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      tower_1 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        pow_le_two_pow_mul_1 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (pow_le_two_pow_mul_1 _ _)
    _ = tower_1 2 (2918 * (g + 12)) := by simp [tower_1, mul_comm]

private theorem tower_monotone (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower_1 h x ≤ tower_1 h y := by
  induction h with
  | zero => simpa [tower_1] using hxy
  | succ h ih => simpa [tower_1] using Nat.pow_le_pow_right (by norm_num) ih

private theorem mul_tower_le_tower_succ {c Y : ℕ} (hc : c ≤ tower_1 2 Y) :
    c * tower_1 3 Y ≤ tower_1 3 (Y + 1) := by
  have h3 : tower_1 3 Y = 2 ^ tower_1 2 Y := by simp [tower_1]
  have h_loc_24669 : tower_1 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [tower_1]
  have h2 : tower_1 2 Y = 2 ^ 2 ^ Y := by simp [tower_1]
  rw [h3, h_loc_24669]
  calc c * 2 ^ tower_1 2 Y ≤ 2 ^ c * 2 ^ tower_1 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + tower_1 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem tower_parameter_bounds (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_le_2297 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [tower_1]
  omega

private theorem tower_linear_combination_bound {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ tower_1 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ tower_1 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := tower_parameter_bounds g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ tower_1 3 Y := by
    have : tower_1 3 Y = 2 ^ tower_1 2 Y := by simp [tower_1]
    have := Nat.lt_two_pow_self (n := tower_1 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * tower_1 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((mul_tower_le_tower_succ hc).trans (tower_monotone 3 hY))

private theorem iterated_power_growth_bounds (local_measure_eq : siegel_generator_iteration_bounds) (g : ℕ) : g ≤ (power_growth_bound (g + 1))^[9 ^ (2 + 1)] g ∧
    (power_growth_bound (g + 1))^[9 ^ (2 + 1)] g ≤ tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (power_growth_bound (g + 1))^[9 ^ (2 + 1)] ((power_growth_bound (g + 1))^[9 ^ (2 + 1)] g) ≤
        tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨h_le_3110, hclosed, h_loc_23921⟩ := local_measure_eq (g + 1)
  obtain ⟨h_loc_11490, -⟩ := h_loc_23921 (power_growth_bound (g + 1)) h_le_3110
  obtain ⟨-, hWY, -, -⟩ := tower_parameter_bounds g
  have analytic_condition_12 : (power_growth_bound (g + 1))^[9 ^ (2 + 1)] ((power_growth_bound (g + 1))^[9 ^ (2 + 1)] g) ≤
      tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((power_bound_le_double_tower g).trans (tower_monotone 2 hWY))
  have h_le_396 := h_loc_11490 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := h_loc_11490 0 (9 ^ (2 + 1)) ((power_growth_bound (g + 1))^[9 ^ (2 + 1)] g)
    ((power_growth_bound (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h_le_396 hS2
  exact ⟨h_le_396, hS2.trans analytic_condition_12, analytic_condition_12⟩

private theorem tower_comparison_bounds (g : ℕ) :
    tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower_1 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        tower_1 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      tower_1 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := tower_parameter_bounds g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : tower_1 3 Y = 2 ^ tower_1 2 Y := by simp [tower_1]
  have h_lt_248 : tower_1 2 Y < tower_1 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have h_le_6773 : tower_1 3 Y + 1 ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := tower_linear_combination_bound (g := g) (m := 0) (R := tower_1 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ tower_1 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (tower_monotone 3 hXY) 1, h_le_6773⟩
theorem parameter_power_bounds (local_measure_eq : siegel_generator_iteration_bounds) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (power_growth_bound (g + 1))^[9 ^ (2 + 1)] g ∧
      (power_growth_bound (g + 1))^[9 ^ (2 + 1)] ((power_growth_bound (g + 1))^[9 ^ (2 + 1)] g) ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower_1 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ tower_1 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (power_growth_bound (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (tower_1 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          tower_1 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨h_le_396, h_loc_6240, analytic_condition_12⟩ := iterated_power_growth_bounds local_measure_eq g
  obtain ⟨h_loc_20011, hle_121, h_le_3293⟩ := tower_comparison_bounds g
  refine ⟨h_le_396, analytic_condition_12.trans (by omega), hle_121.trans h_le_3293, fun R hR => tower_linear_combination_bound hm ?_ hle_121⟩
  have h3 : tower_1 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ tower_1 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [tower_1]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) h_loc_6240)

end w_arith.FieldPointFunctor.ArithmeticDegree
