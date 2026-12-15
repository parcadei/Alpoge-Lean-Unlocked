module
public import P.AnalyticTransformCondition_M17887

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma weierstrass_degree_bound_eq_index : weierstrass_degree_bound_1 = weierstrass_index 160 := rfl

private lemma weierstrass_index_eq : curve_level_bound = weierstrass_index 2170 := rfl

private lemma two_pow_sixteen_le_weierstrass_index {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ weierstrass_index k := by
  unfold weierstrass_index
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma log_sq_ge_eighty {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have exh_100 : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have h_loc_5274 : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma j_height_le_of_surjectivity (hN : WeierstrassArithmetic_3.torsion_reduction_principle) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h_lt_382 : 2 ^ 16 ≤ p) (h_loc_15676 : ¬ mod_prime_surjectivity W p) :
    arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) h_lt_382
  have h := hN F W p hΔ hp h3 h_loc_15676
  have h80 := log_sq_ge_eighty h_lt_382
  simp only [WeierstrassArithmetic_3.combined_arithmetic_bound, Nat.cast_ofNat] at h
  linarith

theorem weierstrass_number_field_criterion : analytic_transform_condition := by
  intro hN F _ _ W p hΔ hp h_loc_3150 _ h_loc_15676
  have h_lt_382 : 2 ^ 16 ≤ p := by
    rw [weierstrass_degree_bound_eq_index] at h_loc_3150
    exact le_trans (two_pow_sixteen_le_weierstrass_index (by norm_num)) h_loc_3150
  exact j_height_le_of_surjectivity hN W hΔ hp h_lt_382 h_loc_15676

theorem weierstrass_field_property : analytic_evaluation_condition_3 := by
  intro hN F _ _ W p hΔ hp h_loc_3150 _ h_loc_15676
  have h_lt_382 : 2 ^ 16 ≤ p := by
    rw [weierstrass_index_eq] at h_loc_3150
    exact le_trans (two_pow_sixteen_le_weierstrass_index (by norm_num)) h_loc_3150
  exact j_height_le_of_surjectivity hN W hΔ hp h_lt_382 h_loc_15676

end Corollaries_1
