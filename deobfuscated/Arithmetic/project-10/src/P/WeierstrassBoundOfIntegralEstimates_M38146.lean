module
public import P.SizeRoot_M66928
import P.ExistsPeriodEndomorphism_M47382
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries_1

open Real CongruenceSubgroup

private lemma one_le_weierstrass_conductor (W : WeierstrassCurve ℤ) : 1 ≤ weierstrass_conductor_1 W := by
  unfold weierstrass_conductor_1 integer_pair_size
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma log_seventeen_twenty_eight_le : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma scaled_log_power_bound {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_12539 : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have h_le_2254 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have h_le_5243 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have exh_100 : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) h_loc_12539
  have h_loc_9582 := log_seventeen_twenty_eight_le
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have ten_101 : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul h_loc_12539 ten_101 (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma sixth_root_eq_twelfth_root_sq {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem weierstrass_bound_of_integral_estimates (hD : period_vanishing_order_bound) (hS : weierstrass_size_twelfth_root_bound) : szpiro_condition_6 := by
  intro h_arg_5202 ε K hε h_le_8804 hK log_height_nat_cast_le_finrank_mul W hΔ stable_subspace_of_commuting_span
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := h_arg_5202 W hΔ
  have h_loc_13141 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := weierstrass_condition_of_lseries _ h_loc_13141
  have h_mem_328 : cusp_form_matches_curve W L f := ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, exists_weighted_homogeneous_monic_relation, h_le_3096⟩ := hD W L M f h_mem_328
  refine ⟨L, M, f, c, D, h_mem_328, hdvd, hc, hper, exists_weighted_homogeneous_monic_relation, ?_⟩
  set N := weierstrass_conductor_1 W
  have hN : 1 ≤ N := one_le_weierstrass_conductor W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have h_loc_9611 := scaled_log_power_bound hM hN hMN
  set S := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have scaled_root_bound := hS ε K hε h_le_8804 hK log_height_nat_cast_le_finrank_mul W hΔ stable_subspace_of_commuting_span
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ sizeRoot_1 ε K N ^ 2 := by
    rw [sixth_root_eq_twelfth_root_sq hS0]
    exact pow_le_pow_left₀ hr0 scaled_root_bound 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := h_le_3096
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * sizeRoot_1 ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot_1 ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * sizeRoot_1 ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end Corollaries_1
