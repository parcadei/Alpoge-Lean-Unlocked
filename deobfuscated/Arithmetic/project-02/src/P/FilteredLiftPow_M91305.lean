import P.AffineChartOfStalkCondition_M73618
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.Tow_100
open E translated_modular_norm E.finite_set_log_bound

def level_growth_condition_1 : Prop := ∀ d t : ℕ, 1 ≤ affine_chart_of_stalk_condition d t ∧ affine_chart_of_stalk_condition d t ≤ 2 ^ (translated_modular_norm.height_one_prime_weight E.ValuationOperatorBounds.dependent_of_analytic_membership d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * affine_chart_of_stalk_condition d t)

theorem filtered_lift_pow {y c a b j : ℕ} (ha : rooted_direction_relation 0 y c a) (hb : b ≤ 2 ^ j) : rooted_direction_relation 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem level_bound_succ_estimates (l : ℕ) : l ≤ ValuationOperatorBounds.level_bound l + 1 ∧ ValuationOperatorBounds.level_bound l + 1 ≤ 2 ^ (l + 7) := by
  have e : ValuationOperatorBounds.level_bound l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [ValuationOperatorBounds.level_bound, ValuationOperatorBounds.mul_pair_indexed_matrix_apply, ValuationOperatorBounds.bounded_constant, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem tower_comparison_bounds {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem level_bound_estimate {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : ValuationOperatorBounds.level_bound l + 1 = S) :
    rooted_direction_relation 0 (S + 2 * S) 40 (pow_mul_unit_identity d r ValuationOperatorBounds.dependent_of_analytic_membership l (ValuationOperatorBounds.level_bound l) (ValuationOperatorBounds.auxiliary_scale l)) := by
  have h_mem_1551 : l ≤ S := hS ▸ (level_bound_succ_estimates l).1
  have small : ∀ {y a : ℕ}, a ≤ y → rooted_direction_relation 0 y 0 a := fun h => filtered_model_lift_of_le_pow (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @nat_bound_of_large_parameter 0 S (by omega)
  have n := @nat_bound_of_large_parameter 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small h_mem_1551).add (n₀ (ValuationOperatorBounds.isa_101 + 2) (by decide))))).add (n₀ 1)
  have κ : rooted_direction_relation 0 (S + 2 * S) 20 (ValuationOperatorBounds.auxiliary_scale l + 1) :=
    ((filtered_lift_pow N (Nat.pow_le_pow_right two_pos (show 2 * ValuationOperatorBounds.level_bound l ≤ 2 * S by omega))).hei_100
      (core_size_succ_le_pow _ _)).mono (by decide)
  have P : rooted_direction_relation 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    filtered_lift_pow ((n₀ 8).mul (small (hd.trans h_mem_1551)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : rooted_direction_relation 0 (S + 2 * S) 0 d := small (by omega)
  have R : rooted_direction_relation 0 (S + 2 * S) 0 r := small (by omega)
  have L : rooted_direction_relation 0 (S + 2 * S) 0 l := small (by omega)
  have M : rooted_direction_relation 0 (S + 2 * S) 0 (ValuationOperatorBounds.level_bound l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n ValuationOperatorBounds.dependent_of_analytic_membership (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem block_size_pos (k : ℕ) : 0 < blockSize_1 k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem natural_number_criterion : level_growth_condition_1 := by
  intro d t
  have e : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = 100 * height_degree_bound_3 d t := by rw [height_one_prime_weight, height_degree_bound_3, ValuationOperatorBounds.analytic_membership_constant_eq]; ring
  have h1 := two_le_height_degree_bound d t
  have h2 := eight_mul_le_height_degree_bound d t
  rw [affine_chart_of_stalk_condition, size, directional_order]
  generalize height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = l at e ⊢
  generalize height_degree_bound_3 d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := level_bound_succ_estimates l
  have K := level_bound_estimate (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (filtered_model_lift_block (by omega) K.prime_condition_change_point).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ tower_comparison_bounds (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), block_size_pos _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end w_arith.Tow_100
