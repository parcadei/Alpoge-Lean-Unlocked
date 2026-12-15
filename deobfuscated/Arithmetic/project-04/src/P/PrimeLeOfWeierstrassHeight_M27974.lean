import P.RootTranslationCondition_M10717

namespace Corollaries_1.zilber_pink_conjecture_1

open AbcStatement_1 Real Module

namespace prime_bound_of_weierstrass_height

private lemma abc_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma prime_bound_by_weighted_height {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ eval_weighted_homogeneous_scale D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with h_arg_1444
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with h_arg_1052
  have tan_101 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have tangent_size_one_of_height_axioms : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have h_loc_12087 : q ^ 60 = (p : ℝ) := by
    rw [h_arg_1052, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_le_7154 : Real.log p = 60 * Real.log q := by
    rw [← h_loc_12087, Real.log_pow]
    norm_num
  have h_loc_3603 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hle_124 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have exh_100 : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) hle_124
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_le_5265 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 tangent_size_one_of_height_axioms
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ eval_weighted_homogeneous_scale D h p := by
    unfold eval_weighted_homogeneous_scale
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : eval_weighted_homogeneous_scale D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold eval_weighted_homogeneous_scale
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left exh_100 (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have h_le_6153 : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← h_loc_12087]; ring
      _ ≤ eval_weighted_homogeneous_scale D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have h_le_4868 : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right h_le_6153 (by positivity)
  have h_loc_18040 : q ≤ B := (pow_le_pow_iff_left₀ tan_101 hB0 (by norm_num)).1 h_le_4868
  calc (p : ℝ) = q ^ 60 := h_loc_12087.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ tan_101 h_loc_18040 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma cast_large_power_of_ten : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma small_prime_height_bound {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv_1 W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (jInv_1 W)) ^ 120 := one_le_pow₀ (by linarith [abc_height_nonneg (jInv_1 W)])
  have h_le_3848 : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have hlo_156 : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [cast_large_power_of_ten]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact h_le_3848.trans hlo_156
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (jInv_1 W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma prime_bound_of_not_surjective (hM : elliptic_number_field_condition_2) (hE : prime_le_weighted_scale_pow) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) (hp : p.Prime)
    (h_loc_15676 : ¬ mod_prime_surjectivity W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv_1 W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, exists_weighted_homogeneous_monic_relation, h_loc_19600, h_loc_10644, hmul, h_loc_18716, h_loc_19729⟩ := hM F W p hΔ commute_adjoin_of_commute_pow h5 h_loc_15676
    have hs := hE p L j Λ A h_loc_10644 hmul h_loc_18716 h_loc_19729
    rw [h_loc_19600] at hs
    rw [cast_large_power_of_ten]
    exact prime_bound_by_weighted_height hp.one_lt.le Module.finrank_pos exists_weighted_homogeneous_monic_relation (abc_height_nonneg _) hs
  · exact small_prime_height_bound W (by omega)

end prime_bound_of_weierstrass_height

open prime_bound_of_weierstrass_height in
theorem prime_le_of_weierstrass_height : prime_bound_of_weierstrass_height := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ commute_adjoin_of_commute_pow hp h_loc_15676 => prime_bound_of_not_surjective hM hE W hΔ commute_adjoin_of_commute_pow hp h_loc_15676, ?_⟩
  intro F _ _ W p hΔ commute_adjoin_of_commute_pow hp hns
  by_cases h5 : 5 ≤ p
  · exact prime_bound_of_not_surjective hM hE W hΔ commute_adjoin_of_commute_pow hp (hN F W p hp h5 hns)
  · exact small_prime_height_bound W (by omega)

end Corollaries_1.zilber_pink_conjecture_1
