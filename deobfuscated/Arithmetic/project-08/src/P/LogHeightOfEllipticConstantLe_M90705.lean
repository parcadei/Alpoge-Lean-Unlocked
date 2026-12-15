module
public import P.LargePrimeWeierstrassExclusion_M63409
public import P.ProjectiveMatrixDescent_M59614

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module Height

private theorem log_height_two_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (2 : F) ≤ finrank ℚ F * log 2 := by
  have h := logHeight₁_add_le (1 : F) 1
  rw [totalWeight_eq_finrank, one_add_one_eq_two] at h
  simpa using h

private theorem log_height_three_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (3 : F) ≤ 2 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_add_le (2 : F) 1
  rw [totalWeight_eq_finrank, show (2 : F) + 1 = 3 by norm_num] at h
  have h2 := log_height_two_le F
  simp only [logHeight₁_one, add_zero] at h
  linarith

private theorem log_height_of_elliptic_constant_le (F : Type) [Field F] [NumberField F] :
    logHeight₁ (1728 : F) ≤ 12 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_mul_le ((2 : F) ^ 6) ((3 : F) ^ 3)
  rw [show (2 : F) ^ 6 * 3 ^ 3 = 1728 by norm_num, logHeight₁_pow, logHeight₁_pow] at h
  have h2 := log_height_two_le F
  have h3 := log_height_three_le F
  push_cast at h
  linarith

private theorem height_le_height_div_j_constant {F : Type} [Field F] [NumberField F] (x : F) :
    ht x ≤ ht (x / 1728) + 9 := by
  have eva_108 : (1728 : F) ≠ 0 := by norm_num
  have h := logHeight₁_mul_le (x / 1728) 1728
  rw [div_mul_cancel₀ x eva_108] at h
  have h1 := log_height_of_elliptic_constant_le F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_two_lt_d9
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

private theorem height_special_j_le {F : Type} [Field F] [NumberField F] (x : F)
    (hx : x / 1728 = 0 ∨ x / 1728 = 1) : ht x ≤ 9 := by
  have h := height_le_height_div_j_constant x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa [ht] using h

private theorem le_of_log_power_bound (c γ : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (h : x ≤ c * 2 ^ γ * log x ^ (21 * γ)) :
    x ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · subst hγ
    simp only [pow_zero, mul_one, Nat.mul_zero] at h ⊢
    nlinarith
  have hn : (0 : ℝ) < 42 * γ := by positivity
  have hle_124 : 0 ≤ log x := Real.log_nonneg hx
  have exh_100 : log x ≤ 42 * γ * x ^ (1 / (42 * γ : ℝ)) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x)
      (by positivity : (0 : ℝ) < 1 / (42 * γ))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have exists_log_height_bound_of_monic : (x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) = √x := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  have ten_101 : log x ^ (21 * γ) ≤ (42 * γ : ℝ) ^ (21 * γ) * √x := by
    calc log x ^ (21 * γ) ≤ (42 * γ * x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) := by gcongr
      _ = (42 * γ : ℝ) ^ (21 * γ) * √x := by rw [mul_pow, exists_log_height_bound_of_monic]
  set K : ℝ := c * 2 ^ γ * (42 * γ) ^ (21 * γ) with hK
  have hxK : x ≤ K * √x := by
    calc x ≤ c * 2 ^ γ * log x ^ (21 * γ) := h
      _ ≤ c * 2 ^ γ * ((42 * γ : ℝ) ^ (21 * γ) * √x) := by gcongr
      _ = K * √x := by rw [hK]; ring
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsK : √x ≤ K := by nlinarith
  calc x = √x ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := by gcongr


private theorem weierstrass_curve_prime_bound (hS : large_prime_weierstrass_exclusion) (c γ d : ℕ) (A : ℝ)
    (hE : weierstrass_bound_at c γ) (hA : EtaleSolution d (1 / 100) A) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_loc_15807 : weierstrass_curve_condition_1 W)
    (hp : p.Prime) (hT : weierstrass_degree_bound_1 ≤ p) (factorial_smul_divided_power : 720 * finrank ℚ F < p)
    (h_loc_15676 : ¬ mod_prime_surjectivity W p) :
    (p : ℝ) ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ := by
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, |A| * (1 + log |(discr F : ℝ)|) = B := ⟨_, rfl⟩
  have hD : 0 ≤ log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hB0 : 0 ≤ B := by rw [← h_arg_4920]; positivity
  have hAB : A * (1 + log |(discr F : ℝ)|) ≤ B := by
    rw [← h_arg_4920]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  rw [mul_assoc 100 |A|, h_arg_4920]
  have hK0 : 0 ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have h_lt_325 : 0 ≤ (c : ℝ) * (2 * (d + 100 * B)) ^ γ := by positivity
  have h_loc_22687 := hS F W p hΔ hp hT factorial_smul_divided_power h_loc_15676
  clear hT hS
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have h_le_3883 : (8 : ℝ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
  have hL : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr
      _ ≤ 8 := by norm_num
      _ ≤ p := h_le_3883
  have exponential_coordinates : 16 ≤ log p ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
  have h_loc_8923 : 2 ^ 17 * log p ^ 4 ≤ log p ^ 21 := by
    rw [show log p ^ 21 = log p ^ 17 * log p ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 17) (by positivity)
  have hh : ht (jInv_1 W) ≤ log p ^ 21 + 100 * B := by
    rcases h_loc_22687 with h | h
    · linarith
    · by_cases hx : jInv_1 W / 1728 = 0 ∨ jInv_1 W / 1728 = 1
      · have := height_special_j_le (jInv_1 W) hx
        linarith
      · push Not at hx
        have h_loc_14065 := hA F hd (jInv_1 W / 1728) hx.1 hx.2
        have height_ratio_le := height_le_height_div_j_constant (jInv_1 W)
        linarith
  have log_height_linear_family : 0 ≤ ht (jInv_1 W) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_loc_21855 := hE F W p hΔ h_loc_15807 hp h_loc_15676
  rw [hd] at h_loc_21855
  have hsum : (d : ℝ) + ht (jInv_1 W) ≤ 2 * max ((d : ℝ) + 100 * B) (log p ^ 21) := by
    linarith [le_max_left ((d : ℝ) + 100 * B) (log p ^ 21),
      le_max_right ((d : ℝ) + 100 * B) (log p ^ 21)]
  have ten_101 : (p : ℝ) ≤ c * (2 * max ((d : ℝ) + 100 * B) (log p ^ 21)) ^ γ :=
    h_loc_21855.trans (by gcongr)
  rcases le_total (log p ^ 21) ((d : ℝ) + 100 * B) with hMN | hMN
  · rw [max_eq_left hMN] at ten_101
    linarith
  · rw [max_eq_right hMN, mul_pow, ← pow_mul, mul_comm 21 γ] at ten_101
    have h2 : (p : ℝ) ≤ c * 2 ^ γ * log p ^ (21 * γ) := by rw [mul_comm 21 γ]; linarith
    have := le_of_log_power_bound c γ p (by linarith) h2
    linarith

private theorem weierstrass_constant_ge_twenty : 20 ≤ curve_level_bound := by
  have h : WeierstrassModel_2.weierstrass_index 3 ≤ curve_level_bound := by
    rw [WeierstrassModel_2.weierstrass_index_formula_1]
    exact WeierstrassModel_2.weierstrass_index_mono (by norm_num)
  have h3 : WeierstrassModel_2.weierstrass_index 3 = 256 := by norm_num [WeierstrassModel_2.weierstrass_index]
  rw [h3] at h
  exact le_trans (by norm_num) h

private theorem log_le_binary_log_succ (n : ℕ) (hn : 1 ≤ n) : log n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log form_nonneg_of_mem (by exact_mod_cast hlt)
  have exc_100 := Real.log_two_lt_d9
  have hlo_200 : 0 < log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  have : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n + 1 := by positivity
    nlinarith
  linarith

private theorem degree_growth_inequality (c γ d A D : ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) :
    720 * d ≤ c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ := by
  set x := 2 * (d + 100 * A * (2 + Nat.log 2 D))
  have hx : 2 * d ≤ x := by omega
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · have : d = 0 := by omega
    simp [this]
  have h_mem_852 : x ≤ x ^ γ := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ γ := Nat.pow_le_pow_right hpos hγ
  calc 720 * d = 360 * (2 * d) := by ring
    _ ≤ c * x ^ γ := Nat.mul_le_mul hc (hx.trans h_mem_852)

private theorem weierstrass_prime_estimate_6 (hS : large_prime_weierstrass_exclusion) (c γ : ℕ)
    (A : ℕ → ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) (hE : weierstrass_bound_at c γ)
    (hA : ∀ d, EtaleSolution d (1 / 100) (A d)) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_loc_15807 : weierstrass_curve_condition_1 W) (hp : p.Prime)
    (h_loc_15676 : ¬ mod_prime_surjectivity W p) :
    p ≤ weierstrass_degree_bound c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
  set d := finrank ℚ F with hd
  set D := (discr F).natAbs with h_arg_1973
  have hlast := degree_growth_inequality c γ d (A d) D hc hγ
  have h_loc_6340 : weierstrass_degree_bound_1 ≤ curve_level_bound := WeierstrassModel_2.degree_bound_le_dedekind_bound
  unfold weierstrass_degree_bound
  generalize curve_level_bound = T at h_loc_6340 ⊢
  by_cases h_loc_16619 : weierstrass_degree_bound_1 ≤ p ∧ 720 * d < p
  swap
  · rw [not_and_or] at h_loc_16619
    rcases h_loc_16619 with h | h
    · omega
    · push Not at h
      omega
  obtain ⟨hT, factorial_smul_divided_power⟩ := h_loc_16619
  have h_loc_17422 := weierstrass_curve_prime_bound hS c γ d (A d) hE (hA d) F hd.symm W p hΔ h_loc_15807 hp hT factorial_smul_divided_power h_loc_15676
  clear hT h_loc_6340
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by simpa [h_arg_1973] using discr_ne_zero F)
  have h_loc_7229 : |(discr F : ℝ)| = (D : ℝ) := by
    rw [h_arg_1973, Nat.cast_natAbs, Int.cast_abs]
  have exh_100 := log_le_binary_log_succ D hD1
  rw [h_loc_7229, abs_of_nonneg (Nat.cast_nonneg _)] at h_loc_17422
  have hmono : (c : ℝ) * (2 * (d + 100 * (A d : ℝ) * (1 + log D))) ^ γ ≤
      c * (2 * (d + 100 * (A d : ℝ) * (2 + Nat.log 2 D))) ^ γ := by
    have h1 : 0 ≤ 1 + log (D : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hD1))
    gcongr _ * (2 * (_ + _ * ?_)) ^ _
    linarith
  have hcast : (p : ℝ) ≤ ((T + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * A d * (2 + Nat.log 2 D))) ^ γ : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ T + 120 * d + 1 := by positivity
    linarith
  exact_mod_cast hcast

public theorem weierstrass_number_field_property_1 : elliptic_number_field_condition := by
  intro hS h_le_4834 c γ A hc hγ hE hA
  have h_loc_3471 : curve_bound_condition (fun d D => weierstrass_degree_bound c γ d (A d) D) := by
    intro F _ _ W p hΔ h_loc_15807 hp hlt hdisc
    have h_le_6587 : 20 ≤ p := by
      have : 20 ≤ weierstrass_degree_bound c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
        have h3 := weierstrass_constant_ge_twenty
        unfold weierstrass_degree_bound
        generalize curve_level_bound = T at h3 ⊢
        omega
      exact le_of_lt (lt_of_le_of_lt this hlt)
    refine h_le_4834 F W p hΔ hp h_le_6587 hdisc ?_
    by_contra h_loc_15676
    have := weierstrass_prime_estimate_6 hS c γ A hc hγ hE hA F W p hΔ h_loc_15807 hp h_loc_15676
    exact absurd hlt (not_lt.mpr this)
  refine ⟨h_loc_3471, ?_⟩
  intro W p hΔ h_loc_15807 hp hlt
  have hd : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hD : (discr ℚ).natAbs = 1 := by rw [discr_rat]; rfl
  refine h_loc_3471 ℚ W p hΔ h_loc_15807 hp (by simpa [hd, hD] using hlt) ?_
  rw [discr_rat]
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

end Corollaries_1
