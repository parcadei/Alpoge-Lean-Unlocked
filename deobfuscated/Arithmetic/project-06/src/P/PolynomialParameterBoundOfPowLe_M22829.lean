module
public import P.NumberFieldLinearIndependenceBound_M66576
import P.TowerMonoRight_M64282

public section

namespace w_arith.HeightOneArithmetic.polynomial_system_and_hypothesis_reduction
open AbcStatement_1 w_arith.LogarithmicHeights_1 w_arith.LogarithmicHeights_1.NaturalArithmetic

private theorem genus_rank_quartic_bound (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have h_loc_12557 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem shifted_cube_le_scaled_square (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem pol_103 {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * genus_bound_2 (4 * (g + 1) ^ 2 + κ * r) + (g * number_field_linear_independence_bound_1 g + (a + 1) * (g * number_field_linear_independence_bound_1 g)) +
      number_field_linear_independence_bound_1 g ≤ genus_degree_bound_3 (g + r) := by
  have hY := genus_rank_quartic_bound g r κ hκ
  have hG := shifted_cube_le_scaled_square g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : genus_bound_2 (4 * (g + 1) ^ 2 + κ * r) ≤ tower_1 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : number_field_linear_independence_bound_1 g ≤ tower_1 8 y :=
    le_tower_mono (pow_le_tower_succ_1 (le_tower 0 _)) (by norm_num) hG
  have h_le_8249 : κ ≤ tower_1 8 y := le_tower_2 (by omega)
  have h_loc_4379 : g ≤ tower_1 8 y := le_tower_2 (by omega)
  have hay : a + 1 ≤ tower_1 8 y := le_tower_2 (by omega)
  have t1 : κ * genus_bound_2 (4 * (g + 1) ^ 2 + κ * r) ≤ tower_1 8 (y + 1) :=
    mul_le_tower_of_succ_le (h := 6) h_le_8249 hB (by omega) (by omega)
  have residue_parameter_endomorphism : g * number_field_linear_independence_bound_1 g ≤ tower_1 8 (y + 1) :=
    mul_le_tower_of_succ_le (h := 6) h_loc_4379 hS (by omega) (by omega)
  have t2 : (a + 1) * (g * number_field_linear_independence_bound_1 g) ≤ tower_1 8 (y + 2) :=
    mul_le_tower_of_succ_le (h := 6) hay residue_parameter_endomorphism (by omega) (by omega)
  have matrix_submodule_bound_combined := add_le_tower_succ (h := 7) residue_parameter_endomorphism t2 (z := y + 3) (by omega) (by omega)
  have integral_base_of_positive_level := add_le_tower_succ (h := 7) t1 matrix_submodule_bound_combined (z := y + 4) (by omega) (by omega)
  have valuation_of_lie_reduction_1 := add_le_tower_succ (h := 7) integral_base_of_positive_level hS (z := y + 5) (by omega) (by omega)
  exact valuation_of_lie_reduction_1.trans (tower_mono_right 8 hY)

theorem genus_bound_le_combined {g κ r : ℕ} (hκ : κ ≤ g) :
    genus_bound_2 (4 * (g + 1) ^ 2 + κ * r) ≤ genus_degree_bound_3 (g + r) :=
  tower_mono_right 8 ((Nat.le_add_right _ 5).trans (genus_rank_quartic_bound g r κ hκ))

theorem genus_linear_sum_le_field_bound {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * genus_bound_2 (4 * (g + 1) ^ 2) + (g * number_field_linear_independence_bound_1 g + (a + 1) * (g * number_field_linear_independence_bound_1 g)) ≤
      genus_degree_bound_3 g := by
  have h := pol_103 (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem genus_bound_le_field_bound (g : ℕ) : genus_bound_2 (4 * (g + 1) ^ 2) ≤ genus_degree_bound_3 g := by
  have h := genus_bound_le_combined (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem genus_tower_le_field_bound (g : ℕ) : tower_1 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ genus_degree_bound_3 g := by
  refine le_tower_mono le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem field_bound_mono {g g' : ℕ} (h : g ≤ g') : genus_degree_bound_3 g ≤ genus_degree_bound_3 g' :=
  tower_mono_right 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end w_arith.HeightOneArithmetic.polynomial_system_and_hypothesis_reduction
