import P.Tower_M26075
import P.ConstantZero_M70548

namespace w_arith.E
open translated_modular_norm AbcStatement_1

namespace finite_set_log_bound

theorem add_tower_le_tower_add (h y c : ℕ) : tower_1 h y + c ≤ tower_1 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower_1 h y := Nat.two_pow_pos _
    rw [tower_1, pow_add]
    nlinarith

theorem tower_monotone (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower_1 h y ≤ tower_1 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (add_tower_le_tower_add h y c)

theorem self_le_tower (h y : ℕ) : y ≤ tower_1 h y := by
  simpa using (Nat.le_add_left y _).trans (add_tower_le_tower_add h 0 y)

def rooted_direction_relation (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower_1 h (y + c)

variable {h y c c' a b : ℕ}

theorem rooted_direction_relation.mono (ha : rooted_direction_relation h y c a) (hc : c ≤ c') : rooted_direction_relation h y c' a :=
  ha.trans (tower_monotone (h + 2) (Nat.add_le_add_left hc y))
theorem rooted_direction_relation.hei_100 (ha : rooted_direction_relation h y c a) (hb : b ≤ a) : rooted_direction_relation h y c b := hb.trans ha
theorem filtered_model_lift_of_le_pow (ha : a ≤ 2 ^ (y + c)) : rooted_direction_relation h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (self_le_tower (h + 1) _))
theorem nat_bound_of_large_parameter (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : rooted_direction_relation h y 0 a :=
  filtered_model_lift_of_le_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem rooted_direction_relation.pow (ha : rooted_direction_relation h y c a) (e : ℕ) : rooted_direction_relation h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (add_tower_le_tower_add h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem rooted_direction_relation.mul (ha : rooted_direction_relation h y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation h y (max c c' + 2) (a * b) :=
  (rooted_direction_relation.pow (a := 2 ^ 2 ^ tower_1 h (y + max c c')) le_rfl 2).hei_100
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem rooted_direction_relation.add (ha : rooted_direction_relation h y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation h y (max c c' + 2) (a + b) := by
  refine (rooted_direction_relation.pow (a := 2 ^ 2 ^ tower_1 h (y + max c c')) le_rfl 2).hei_100
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem rooted_direction_relation.exp (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem rooted_direction_relation.up (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y c a := ha.exp.hei_100 Nat.lt_two_pow_self.le
theorem rooted_direction_relation.compare_scaled_points (ha : rooted_direction_relation (h + 1) y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation (h + 1) y (max c c' + 2) (a ^ b) :=
  (rooted_direction_relation.mul (a := 2 ^ 2 ^ tower_1 h (y + c)) le_rfl hb).exp.hei_100
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem rooted_direction_relation.prime_condition_change_point (ha : rooted_direction_relation h y c a) : rooted_direction_relation h (y + c) 0 a := ha
theorem rooted_direction_relation.filtered_model_lift_add (ha : rooted_direction_relation h (y + c) c' a) : rooted_direction_relation h y (c + c') a := by
  rwa [rooted_direction_relation, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : rooted_direction_relation h y 0 k)
include hy hk

theorem filtered_model_lift_block : rooted_direction_relation h y 30 (blockSize_1 k) := by
  have n := @nat_bound_of_large_parameter h y hy
  have shifted_commutator_sandwich_eq_zero := hk.add (n 1)
  have mul_106 := hk.add (n 2)
  exact (((n 32).mul (shifted_commutator_sandwich_eq_zero.pow 2)).mul (((((n 128).mul (mul_106.pow 2)).mul (mul_106.pow 5)).add ((n 16).mul (mul_106.pow 5))).add
    ((n 16).mul (shifted_commutator_sandwich_eq_zero.pow 3)))).mono (by decide)

theorem filtered_model_lift_succ : rooted_direction_relation (h + 1) y 80 (ConstantFamily_1.comparisonConstantDiagonal_1 k) := by
  have n₀ := @nat_bound_of_large_parameter h y hy
  have n := @nat_bound_of_large_parameter (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).compare_scaled_points b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).compare_scaled_points ((n₀ 25).add b₀)).mul (E.compare_scaled_points (b₀.add (n₀ 2)))).compare_scaled_points ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.compare_scaled_points ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem filtered_model_lift_add_three : rooted_direction_relation (h + 3) y 100 (constantM_1 ConstantFamily_1.comparisonConstantDiagonal_1 auxiliaryConstant_1 k) := by
  have n := @nat_bound_of_large_parameter (h + 1) y hy
  have D := (filtered_model_lift_succ (le_add_right hy) ((nat_bound_of_large_parameter hy 20).mul (hk.pow 4)).prime_condition_change_point).filtered_model_lift_add
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem filtered_model_lift_zero : rooted_direction_relation (h + 6) y 130 (constantZero_1 k) := by
  have n := @nat_bound_of_large_parameter (h + 6) y hy
  have S : rooted_direction_relation (h + 3) y 12 (ConstantTuple_1.constantSizeC_1 (1000 * k ^ 8)) :=
    (((nat_bound_of_large_parameter hy 1000).mul (hk.pow 8)).add (nat_bound_of_large_parameter hy 4)).exp.exp.exp.mono (by decide)
  have M := (filtered_model_lift_add_three (le_add_right hy) S.prime_condition_change_point).filtered_model_lift_add
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem core_size_succ_le_pow (S N : ℕ) : ValuationOperatorBounds.core_size_bound S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [ValuationOperatorBounds.core_size_bound]
  | succ S ih =>
    rw [ValuationOperatorBounds.core_size_bound, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [ValuationOperatorBounds.pow_mul_pow_mem, ValuationOperatorBounds.core_size_bound]
    nlinarith

theorem analytic_dependence_estimate (d t : ℕ) : rooted_direction_relation 7 (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) 300 (exists_preimage_of_mem_degree_zero d t) := by
  have e : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = 100 * height_degree_bound_3 d t := by rw [height_one_prime_weight, height_degree_bound_3, ValuationOperatorBounds.analytic_membership_constant_eq]; ring
  have h1 := two_le_height_degree_bound d t
  have h2 := eight_mul_le_height_degree_bound d t
  rw [exists_preimage_of_mem_degree_zero, combined_effective_bound, directional_order, theta_conjugation_inverse_matrix]
  generalize height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = l at e ⊢
  generalize height_degree_bound_3 d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @nat_bound_of_large_parameter 0 l hy
  have n := @nat_bound_of_large_parameter 1 l hy
  have L : rooted_direction_relation 0 l 0 l := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have R : rooted_direction_relation 0 l 0 r := L.hei_100 (by omega)
  have D : rooted_direction_relation 0 l 0 d := L.hei_100 (by omega)
  have m0 : 2 * ValuationOperatorBounds.level_bound l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [ValuationOperatorBounds.level_bound, ValuationOperatorBounds.mul_pair_indexed_matrix_apply, ValuationOperatorBounds.bounded_constant, pow_succ]
    omega
  have M : rooted_direction_relation 0 l 8 (ValuationOperatorBounds.level_bound l) := filtered_model_lift_of_le_pow (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : rooted_direction_relation 0 l 8 (2 ^ (2 * ValuationOperatorBounds.level_bound l)) := Nat.pow_le_pow_right two_pos m0
  have κ : rooted_direction_relation 1 l 30 (ValuationOperatorBounds.auxiliary_scale l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (ValuationOperatorBounds.isa_101 + 2) (by decide))))).add (n₀ 1)).up.compare_scaled_points S).hei_100 (core_size_succ_le_pow _ _)).mono
      (by decide)
  have K : rooted_direction_relation 1 l 40 (pow_mul_unit_identity d r ValuationOperatorBounds.dependent_of_analytic_membership l (ValuationOperatorBounds.level_bound l) (ValuationOperatorBounds.auxiliary_scale l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ ValuationOperatorBounds.dependent_of_analytic_membership (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).compare_scaled_points (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (filtered_model_lift_block (le_add_right hy) K.prime_condition_change_point).filtered_model_lift_add
  have B := (filtered_model_lift_zero (le_add_right hy) O.prime_condition_change_point).filtered_model_lift_add
  have C : rooted_direction_relation 0 l 20 (r * F.ideal_complexity_bound d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @nat_bound_of_large_parameter 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem local_weight_exponential_bound (d t : ℕ) : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = 8800 * (2 ^ d * (t + 2)) := by rw [height_one_prime_weight, ValuationOperatorBounds.analytic_membership_constant_eq]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end finite_set_log_bound
open finite_set_log_bound

theorem degree_preimage_bound_le_tower (d n : ℕ) : exists_preimage_of_mem_degree_zero d n ≤ tower_1 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (analytic_dependence_estimate d n) (tower_monotone 9 ((Nat.add_le_add_left (by decide) _).trans (local_weight_exponential_bound d n)))

theorem matrix_submodule_le_tower (n : ℕ) : matrix_submodule n ≤ tower_1 10 (2 ^ 15 * (n + 2)) := by
  have h3 : rooted_direction_relation 8 (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership 1 n) 2 3 := filtered_model_lift_of_le_pow (by rw [pow_add]; have := Nat.two_pow_pos (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership 1 n); omega)
  exact le_trans ((h3.compare_scaled_points (analytic_dependence_estimate 1 n)).mono (c' := 302) (by decide)) (tower_monotone 10 (local_weight_exponential_bound 1 n))

theorem uniform_condition_of_etale_solutions (h : ∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (exists_preimage_of_mem_degree_zero d n)) : additive_growth_condition := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (degree_preimage_bound_le_tower d n)) (zero_le_one.trans (one_le_number_field_log_bound_1 F))))

theorem uniform_bound_of_natural_inequalities (h : ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (matrix_submodule n)) : sum_product_condition_1 := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (matrix_submodule_le_tower n)) (by positivity))

end w_arith.E
