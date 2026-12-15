module
public import P.WeierstrassBoundOfWittDiscriminant_M98431
public import P.PrimeSetHeight_M06402
public import P.HeightNatCast_M88552
public import P.PrimeWeightLeHeightDiv_M61066
public import P.FinitePlaceOrderInv_M22388
public import P.FinitePlaceOrderNatEqZero_M94826
public import P.ExplicitHeightConstantBound_M56614
public import P.LargePrimeEstimates_M46492
public import P.WeierstrassHeightGrowthBound_M73226
public import P.PowMulLogPowLtFourthRoot_M24905

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem large_prime_height_contradiction {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : weierstrass_bound_1 d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * weierstrass_height_bound d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, h_loc_16619⟩ := large_prime_estimates hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_of_growth hprime hη₁ h_loc_16619
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_22276 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have h_le_8100 := weierstrass_height_growth_bound hd hD hc hη hη₁ hh hL hH
  have weight_difference_bound := pow_mul_log_pow_lt_fourth_root hd hX (p := p) hp
  linarith

theorem prime_bound_of_field_condition_1 (hC : j_height_bound_of_prime_set_estimate) : elliptic_period_condition := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp h_loc_16619 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_of_growth hp hη₁ h_loc_16619
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := height_nat_cast_2 (F := F) 1728
        push_cast at h
        rw [h]
    have h_loc_9582 := log_1728_lt_eight
    rw [le_div_iff₀ hη]
    have h_loc_102 : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨degree_budget, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := prime_set_height_add_le j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := small_error_estimate hη hh (by linarith) h_loc_16619 hS
    have h_loc_1517 := kappa_error_bound hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := h_loc_1517
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      degree_budget hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact explicit_height_constant_bound hκ₁ hκ hc hL hb

private lemma j_height_log_bound (hR : dedekind_field_condition_1) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : number_field_height_bound_with_two_constants F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + j_pair_height_bound M p j j' +
      prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ j_pair_height_bound M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have abv_100 : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have h_lt_1269 : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := height_nat_cast_2 (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        j_pair_height_bound M p j j' +
          prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg h_lt_1269 hh
      positivity
    linarith
  · obtain ⟨degree_budget, hj₁⟩ := not_or.1 hj
    have height_ratio_le := height_le_height_div_add_log j 1728 (by norm_num)
    push_cast at height_ratio_le
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero degree_budget (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M degree_budget hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := j_pair_height_add_bad_primes_le j j' p M hM
    have : logarithmicRadical_1 (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        j_pair_height_bound M p j j' +
          prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem prime_bound_of_field_condition (hR : dedekind_field_condition_1) : joint_j_height_log_prime_bound := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp h_loc_16619 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := one_le_log_of_growth hp hη₁ h_loc_16619
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := small_error_estimate hη (add_nonneg hh₁ hh₂) (by linarith) h_loc_16619 hS
  have hb₁ := j_height_log_bound hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := j_height_log_bound hR habc (by linarith) hc j₂ j₁ hp hM
  rw [j_pair_height_bound_comm] at hb₂
  exact height_inequality_of_error_bounds hκ₁ hκ hc hL hh₁ hh₂ hP (prime_weight_le_height_div j₁ hM)
    (prime_weight_le_height_div j₂ hM) hb₁ hb₂

private lemma one_le_degree_and_abs_discriminant (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem dedekind_weierstrass_principle : modular_curve_reduction_condition := by
  intro hH hS h_le_5518 F _ _ κ c hκ₁ hκ hc habc W σ p hΔ commute_adjoin_of_commute_pow hp hp'
  by_contra h_loc_15676
  obtain ⟨hd, hD⟩ := one_le_degree_and_abs_discriminant F
  obtain ⟨-, h_loc_18083, hM2, h_loc_16619⟩ := large_prime_estimates hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_loc_19600 := hH F κ c hκ₁ hκ hc habc (jInv_1 W) p hp h_loc_16619
    (hS F W σ p _ hΔ commute_adjoin_of_commute_pow hp h_loc_18083 hM hM2 h_loc_15676)
  have hh : 0 ≤ ht (jInv_1 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact large_prime_height_contradiction hd hD hκ₁ hκ hc hh hp hp' (by linarith) (h_le_5518 F W σ p hΔ commute_adjoin_of_commute_pow hp h_loc_15676)

theorem core_condition_holds_3 : uniform_weierstrass_height_of_local_conditions := by
  intro contains_special_linear_2 h_mem_2065 h_le_822 h_le_6846 h_arg_12832 h_loc_16911 F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ h_loc_5479 hp hp' hcong
  obtain ⟨hd, hD⟩ := one_le_degree_and_abs_discriminant F
  obtain ⟨h_loc_13987, h_loc_18083, hM2, h_loc_16619⟩ := large_prime_estimates hd hD hκ₁ hκ hc hp'
  by_cases hnl : weierstrass_curve_equivalence W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_loc_19600 := h_le_6846 F κ c hκ₁ hκ hc habc (jInv_1 W₁) (jInv_1 W₂) p hp h_loc_16619
      (h_le_822 F W₁ W₂ p _ hΔ₁ h_loc_5479 hnl hp h_loc_18083 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv_1 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv_1 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact large_prime_height_contradiction hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (h_mem_2065 F W₁ W₂ p _ hΔ₁ h_loc_5479 hnl hp hcong rfl)
  · exact h_loc_16911 F W₁ W₂ hΔ₁ h_loc_5479 (h_arg_12832 F W₁ W₂ p hΔ₁ h_loc_5479 hp h_loc_13987 hcong hnl fun commute_adjoin_of_commute_pow ↦
      contains_special_linear_2 F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (commute_adjoin_of_commute_pow _) hp hp')

end Corollaries_1
