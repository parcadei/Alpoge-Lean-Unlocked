module
public import P.LargePrimeHeightContradiction_M15040
public import P.LargePrimeEstimates_M06540
public import P.ScaledPowerLtPrime_M71260

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem weierstrass_bound_of_auxiliary_estimates (c γ : ℕ) (hE : weierstrass_bound_at c γ) (hC : j_height_bound_of_prime_set_estimate)
    (hS : weierstrass_dedekind_condition) : parameter_bound_condition_1 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ commute_adjoin_of_commute_pow hp hp'
  by_contra h_loc_15676
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, h_loc_18083, hM2, h_loc_16619⟩ := large_prime_estimates_1 hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_loc_19600 := prime_bound_of_field_condition_1 hC F κ a hκ₁ hκ ha habc (jInv_1 W) p hp h_loc_16619
    (hS F W (Classical.arbitrary _) p _ hΔ (commute_adjoin_of_commute_pow _) hp h_loc_18083 hM hM2 h_loc_15676)
  have hh : 0 ≤ ht (jInv_1 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := scaled_power_lt_prime hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ commute_adjoin_of_commute_pow hp h_loc_15676
  linarith

theorem weierstrass_bound_of_dedekind_condition (c γ : ℕ) (hE : weierstrass_bound_at c γ)
    (hCE : weierstrass_height_bound_3 c γ) (hR : dedekind_field_condition_1) (hC : j_height_bound_of_prime_set_estimate)
    (hS : weierstrass_dedekind_condition)
    (h_le_822 : weierstrass_integrality_condition_1) (h_arg_12832 : curve_relation_of_nonequivalence) (h_loc_16911 : weierstrass_relation_implication) :
    parameter_growth_condition c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ h_loc_5479 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨h_loc_13987, h_loc_18083, hM2, h_loc_16619⟩ := large_prime_estimates_1 hd hκ₁ hκ ha hp'
  by_cases hnl : weierstrass_curve_equivalence W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_loc_19600 := prime_bound_of_field_condition hR F κ a hκ₁ hκ ha habc (jInv_1 W₁) (jInv_1 W₂) p hp h_loc_16619
      (h_le_822 F W₁ W₂ p _ hΔ₁ h_loc_5479 hnl hp h_loc_18083 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv_1 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv_1 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := scaled_power_lt_prime hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ h_loc_5479 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact h_loc_16911 F W₁ W₂ hΔ₁ h_loc_5479 (h_arg_12832 F W₁ W₂ p hΔ₁ h_loc_5479 hp h_loc_13987 hcong hnl fun commute_adjoin_of_commute_pow ↦
      weierstrass_bound_of_auxiliary_estimates c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ commute_adjoin_of_commute_pow hp hp')

end Corollaries_1
