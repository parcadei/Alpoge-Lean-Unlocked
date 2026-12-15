module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma natural_inequality_mono_1 {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma weierstrass_conductor_pos (W : WeierstrassCurve ℤ) : 0 < (weierstrass_conductor_1 W : ℝ) := by
  unfold weierstrass_conductor_1 integer_pair_size
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma log_six_lt_two : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma log_bound_simplification (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_loc_9582 : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have abv_100 : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem dedekind_curve_finite_set_property : different_norm_condition := by
  intro h_loc_14065 K hK m W hΔ stable_subspace_of_commuting_span
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((szpiro_index_bound m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [szpiro_index_bound]
    push_cast
    ring
  set K' : ℝ := max ((K (szpiro_index_bound m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have log_height_nat_cast_le_finrank_mul : NaturalInequalityAt_1 (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact natural_inequality_mono_1 (hK (szpiro_index_bound m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have h_le_8804 : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := h_loc_14065 _ K' hε0 h_le_8804 hK1 log_height_nat_cast_le_finrank_mul W hΔ stable_subspace_of_commuting_span
  have hN := weierstrass_conductor_pos W
  rw [Real.log_mul (by norm_num) hN.ne', log_bound_simplification] at h
  have hC : ((szpiro_recursive_growth_bound K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [szpiro_recursive_growth_bound, hK']
    push_cast
    ring
  rw [hC]
  have h_loc_3459 := log_six_lt_two
  have h_loc_21707 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_lt_196 : 0 < log 6 := Real.log_pos (by norm_num)
  have matrix_comparison_of_local_data : 0 ≤ log K' := Real.log_nonneg hK1
  have h_le_8571 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have prime_bound_le : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha matrix_comparison_of_local_data
  have h_loc_22528 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_loc_21707]; linarith)
  nlinarith
