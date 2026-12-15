import P.LogBoundOfPlaceEstimates_M08044
import P.FilteredLiftPow_M91305

namespace w_arith.triple_place_condition
open E translated_modular_norm E.finite_set_log_bound MultivariatePolynomialCoefficients
open Tow_100 (filtered_lift_pow)

theorem filtered_model_lift_absorb {y c y' a : ℕ} (h : rooted_direction_relation 0 y c a) (le : y + c ≤ y') : rooted_direction_relation 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem filtered_model_lift_of_le_pow_1 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : rooted_direction_relation 0 y 0 a :=
  filtered_model_lift_of_le_pow (h.trans (Nat.pow_le_pow_right two_pos le))

theorem filtered_lift_comparison_constant {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : rooted_direction_relation 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : rooted_direction_relation 0 y 0 K) : rooted_direction_relation 0 (y + 3 * i + 100) 0 (ConstantFamily_1.comparisonConstant_1 (a ^ 2) a K) := by
  have n := @nat_bound_of_large_parameter 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : rooted_direction_relation 0 y 0 (a ^ 2) := filtered_model_lift_of_le_pow_1 ha hi
  have A : rooted_direction_relation 0 y 0 a := b.hei_100 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := filtered_lift_pow
    (((filtered_lift_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (filtered_lift_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, rooted_direction_relation 0 y c z → c ≤ 30 → rooted_direction_relation 0 (y + 2 * i + 30) 0 z := fun h hc => filtered_model_lift_absorb h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (filtered_model_lift_absorb H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := filtered_lift_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact filtered_model_lift_absorb ((((filtered_model_lift_absorb X (show _ ≤ y + 3 * i + 60 by omega)).mul (filtered_model_lift_absorb Z (by omega))).add
    (filtered_model_lift_absorb (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem scaled_log_le_dyadic_bound {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * PrimePowerResidues.logarithmic_growth_index_1 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : PrimePowerResidues.logarithmic_scale a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold PrimePowerResidues.logarithmic_scale mem_sup_multiples_iff
    omega
  have hh : PrimePowerResidues.logarithmic_scale a * PrimePowerResidues.log_growth_index a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold PrimePowerResidues.log_growth_index; omega)).trans_eq (by ring)
  rw [PrimePowerResidues.logarithmic_growth_index_1, show P ^ 3 = P * P * P by ring]
  omega

theorem filtered_model_lift_prime_power_level {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : rooted_direction_relation 0 y 0 k) : rooted_direction_relation 0 (y + 10 * j + 200) 0 (prime_power_level_bound a k) := by
  have n := @nat_bound_of_large_parameter 0 y hy
  have polynomial_differentiation : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : rooted_direction_relation 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := filtered_lift_comparison_constant (y := y + 6) (by omega) polynomial_differentiation (by omega) (filtered_model_lift_absorb (filtered_lift_pow h2 polynomial_differentiation) (by omega))
    K.prime_condition_change_point
  have m := ((filtered_model_lift_absorb (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((filtered_model_lift_absorb (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact filtered_model_lift_absorb (filtered_lift_pow Q (scaled_log_le_dyadic_bound ha)) (by omega)

theorem filtered_model_lift_prime_residue {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : rooted_direction_relation 0 (2 * x + 100) 0 k) :
    rooted_direction_relation 0 (50 * x + 500) 0 (prime_residue_bound_of_binary_bound a k) := by
  have n := @nat_bound_of_large_parameter 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : rooted_direction_relation 0 (10 * x + 140) 0 (log_card_bound (6 * a ^ 2) (1000 * k ^ 8)) :=
    filtered_model_lift_absorb (filtered_lift_pow
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := filtered_model_lift_absorb (filtered_model_lift_prime_power_level (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @nat_bound_of_large_parameter 0 (50 * x + 450) (by omega) 1
  have A := filtered_model_lift_absorb (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact filtered_model_lift_absorb (((A.mul (((M.add one).mul (filtered_model_lift_absorb T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem valuation_level_complexity_bound {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : ValuationOperatorBounds.level_bound l + 1 ≤ 2 ^ x) :
    rooted_direction_relation 0 (2 * x + 100) 0 (blockSize_1 (pow_mul_unit_identity d r ValuationOperatorBounds.dependent_of_analytic_membership l (ValuationOperatorBounds.level_bound l) (polynomial_complexity_bound_9 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → rooted_direction_relation 0 x 0 a := fun h => filtered_model_lift_of_le_pow (h.trans Nat.lt_two_pow_self.le)
  have n := @nat_bound_of_large_parameter 0 x hx
  have M : rooted_direction_relation 0 x 0 (ValuationOperatorBounds.level_bound l + 1) := filtered_model_lift_of_le_pow hm
  have dot_product_singleton_words : 2 * ValuationOperatorBounds.level_bound l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (ValuationOperatorBounds.isa_101 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, rooted_direction_relation 0 x c z → c ≤ 20 → rooted_direction_relation 0 (x + (x + 1)) 0 z := fun h hc => filtered_model_lift_absorb h (by omega)
  have fac : rooted_direction_relation 0 (x + (x + 1)) 1 (2 * ValuationOperatorBounds.level_bound l).factorial :=
    (filtered_lift_pow (filtered_model_lift_of_le_pow dot_product_singleton_words) dot_product_singleton_words).hei_100 (Nat.factorial_le_pow _)
  have κ : rooted_direction_relation 0 (x + (x + 1)) 20 (polynomial_complexity_bound_9 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (filtered_lift_pow (N.add (n 1)) dot_product_singleton_words)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : rooted_direction_relation 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    filtered_lift_pow ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : rooted_direction_relation 0 (x + (x + 1)) 40 (pow_mul_unit_identity d r ValuationOperatorBounds.dependent_of_analytic_membership l (ValuationOperatorBounds.level_bound l) (polynomial_complexity_bound_9 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n ValuationOperatorBounds.dependent_of_analytic_membership (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact filtered_model_lift_absorb (filtered_model_lift_block (by omega) K.prime_condition_change_point) (by omega)

theorem triple_place_family_bound_lt_tower : triple_place_condition.finite_set_log_bound := by
  intro d t
  have hs := (Tow_100.natural_number_criterion d t).2.1
  have el : height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t = 8800 * (2 ^ d * (t + 2)) := by rw [height_one_prime_weight, ValuationOperatorBounds.analytic_membership_constant_eq]; ring
  have eval_append_rename_right : height_degree_bound_3 d t = 88 * (2 ^ d * (t + 2)) := by rw [height_degree_bound_3]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : rooted_direction_relation 0 (2 * x + 100) 0 (size d t) :=
    valuation_level_complexity_bound (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := filtered_model_lift_prime_residue (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → rooted_direction_relation 0 (50 * x + 500) 0 a := fun h =>
    filtered_model_lift_of_le_pow_1 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := height_degree_bound_3 d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @nat_bound_of_large_parameter 0 (50 * x + 500) (by omega)
  have C : rooted_direction_relation 0 (50 * x + 500) 20 (height_degree_bound_3 d t * F.ideal_complexity_bound d (height_degree_bound_3 d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : finite_family_bound_of_bounds prime_residue_bound_of_binary_bound d t + 1 ≤ AbcStatement_1.tower_1 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (filtered_model_lift_absorb Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have integral_polynomial_hypothesis_of_aux_conditions : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (tower_monotone 2 (by rw [integral_polynomial_hypothesis_of_aux_conditions]; omega)))

end w_arith.triple_place_condition
