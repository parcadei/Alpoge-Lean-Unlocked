module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem one_le_integer_pair_modulus (A B : ℤ) : 1 ≤ integer_pair_modulus A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem abs_invariant_le_pair_scale (A B : ℤ) :
    (weierstrass_invariant A B).natAbs ≤ 31 * integer_pair_scale A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [weierstrass_invariant, integer_pair_scale]
  linarith

private theorem half_le_rpow_neg_inv {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (h_mem_1604 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT h_mem_1604 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem pair_modulus_threshold_estimate (hfac : finite_prime_condition_8) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (h_loc_10644 : szpiro_pair_condition A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : weierstrass_invariant A B ≠ 0) (hN : (integer_pair_modulus A B : ℝ) ≤ X)
    (h_mem_1729 : X / s < integer_pair_modulus A B) (blo_104 : s ^ 2 < integer_pair_bound A B) :
    model_range_condition X (X * s / 31) A B := by
  refine ⟨h_loc_10644, hA, hB, hD, hN, ?_⟩
  have height_bound_prod : (integer_pair_modulus A B : ℝ) * integer_pair_bound A B = (weierstrass_invariant A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have h_le_2133 : ((weierstrass_invariant A B).natAbs : ℝ) ≤ 31 * integer_pair_scale A B := by
    exact_mod_cast abs_invariant_le_pair_scale A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (integer_pair_modulus A B : ℝ) * integer_pair_bound A B :=
    hXs ▸ mul_lt_mul'' h_mem_1729 blo_104 (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem integer_pair_modulus_bound : prime_finset_condition_12 := by
  intro hfac h_loc_21657 C₁ C₂ log_height_le_of_size_bound h_loc_11649 n X T hX hT S hS
  have h_loc_24386 : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (measure_partition_size n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases integral_base_eq : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast half_le_rpow_neg_inv (k := 12) (by norm_num) hT (by norm_num [integral_base_eq])
    have h := h_loc_11649 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at integral_base_eq
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have h_loc_23778 : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have h_loc_8867 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (integer_pair_modulus q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (integer_pair_modulus q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (integer_pair_modulus q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := h_loc_21657 n X hX S₀ fun q hq => by
    obtain ⟨h_mem_1460, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q h_mem_1460).1, hq, (hS q h_mem_1460).2.1, (hS q h_mem_1460).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            h_loc_11649 n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨h_monic_15, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp h_monic_15).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow h_loc_24386.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [h_loc_23778]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ integer_pair_modulus q.1 q.2 := by
          exact_mod_cast one_le_integer_pair_modulus q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have int_109 : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast half_le_rpow_neg_inv (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add h_loc_24386]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          log_height_le_of_size_bound n X _ hX int_109 S₂ fun q hq => by
            obtain ⟨h_monic_15, h_mem_1729⟩ := Finset.mem_filter.mp hq
            obtain ⟨h_mem_1460, hax⟩ := Finset.mem_filter.mp h_monic_15
            obtain ⟨h_loc_10644, hD, hN, blo_104⟩ := hS q h_mem_1460
            push Not at hax h_mem_1729
            exact pair_modulus_threshold_estimate hfac h_loc_24386.le hs0 h_loc_10644 hax.1 hax.2 hD hN h_mem_1729
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow h_loc_24386.le hs0.le, h_loc_23778,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end Corollaries_1.ConductorCount_1
