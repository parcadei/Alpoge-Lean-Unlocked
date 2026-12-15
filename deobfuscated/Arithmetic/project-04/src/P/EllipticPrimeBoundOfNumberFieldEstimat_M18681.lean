module
public import P.IsScalarMatrix_M39924
public import P.NumberFieldBoundOfEtaleSolution_M47168
public import P.HeightMulLe_M99787
public import P.DiscriminantLogBound_M72190

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 Corollaries_1 NumberField Real Module

theorem elliptic_prime_bound_of_number_field_estimates (h_arg_9639 : dedekind_weierstrass_hypothesis) (h_le_7493 : weierstrass_invariant_condition)
    (h_loc_5159 : weierstrass_dedekind_condition) (h_le_7042 : elliptic_period_condition) (h_arg_10509 : weierstrass_conductor_bound (10 ^ 700) 120)
    (h_le_7064 : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → weierstrass_reduction_condition_at_nat W p →
        ¬ mod_prime_surjectivity W p ∧ arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 80)
    {A B : ℕ → ℕ} (h_mono_1 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ EtaleSolution d (1 / 6) (A d))
    (hB : elliptic_bound_condition B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : weierstrass_field_generator_condition V p) (hp : p.Prime) (h_loc_1026 : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, h_loc_15807, -, h_loc_16866⟩ := id hV
  have h_le_939 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have exists_normalized_moment_derivative : 1 ≤ d := le_trans h_le_939 h_loc_1026
  have hA1 := (hA d).1
  have h_loc_15004 : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ exists_normalized_moment_derivative
  have h_le_735 : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ h_loc_15004) hA1
  have h_ne_zero_1198 : 0 < A d := lt_of_lt_of_le (by norm_num) h_le_735
  have h_loc_21255 : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ h_ne_zero_1198 (by norm_num)
  have h_lt_53 : 10 ^ 30 < p := by omega
  have five_le_prime_1 : 5 ≤ p := by omega
  have h_le_8525 : 1000 ≤ p := by omega
  have h_le_7791 : 288 ^ 2 ≤ p := by omega
  have h_le_2475 : 10 ^ 40 ≤ p := by
    have h_le_2297 : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left h_le_735 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have h_le_2351 : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have h_monic_25 : 1000 * B (60 * d ^ 2) < p := by omega
  have h_loc_406 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_le_3989 : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have h_loc_14985 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast h_le_735
  have h_loc_10295 : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, h_loc_12726, -, h_loc_15676⟩ := large_prime_log_bounds h_loc_406 h_le_3989 h_loc_10295
  have hle_124 : 0 ≤ log (p : ℝ) := le_trans zero_le_one h_loc_12726
  obtain ⟨h_arg_8241, h_loc_23654⟩ := h_le_7064 K V p hΔ hp five_le_prime_1 h_loc_16866
  have h_loc_2301 := h_arg_9639 B hB K V p d hV hp h_loc_1026 h_le_2475 h_le_2351 h_monic_25
  have hh : 0 ≤ ht (jInv_1 V) := ht_nonneg_of_number_field _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have hlo_118 : 0 ≤ log (naturalRadical_1 (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < naturalRadical_1 (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have h_loc_3523 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast h_le_939
  have h_loc_23596 : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast h_loc_1026
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (naturalRadical_1 (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (h_le_7493 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right h_loc_23596 hlo_118
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) h_loc_23596 2)
        (log_le_log (by linarith) h_loc_23596) (log_nonneg h_loc_3523) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : number_field_height_bound_with_two_constants K (7 / 6) c := by
    have h := number_field_bound_of_etale_solution (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have h_loc_18716 := h_loc_5159 K V σ p 288 hΔ (h_loc_15807 σ) hp h_le_8525 (by norm_num) h_le_7791 h_arg_8241
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have h_le_8100 : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have h_loc_14054 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_14985 2)
    have period_coordinates_2 : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ h_loc_12726 (by norm_num)
    have coefficient_norm_4 : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ h_loc_12726
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have h_loc_4369 := mul_le_mul_of_nonneg_right h_loc_14054 hX
    nlinarith
  have h_loc_15136 := h_le_7042 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (jInv_1 V) p hp h_le_8100
    (by rw [hceil]; exact h_loc_18716)
  have h_le_2133 : ht (jInv_1 V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at h_loc_15136
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast h_mono_1 h_loc_1026
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (jInv_1 V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := h_loc_15136
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (jInv_1 V)) ^ 120 := by
    have h := h_arg_10509 K V p hΔ h_loc_15807 hp h_loc_16866
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact discriminant_log_bound (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) h_loc_406 h_le_3989 h_loc_10295 hh h_le_2133
    hdisc h_loc_2301 h_loc_23654 himage

end Corollaries_1.SubspaceDegree
