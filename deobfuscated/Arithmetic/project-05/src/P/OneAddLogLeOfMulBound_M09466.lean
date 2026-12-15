module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

private lemma one_le_natural_radical_1 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 m : ℝ) := by
  have h : 0 < AbcStatement_1.naturalRadical_1 m := by
    unfold AbcStatement_1.naturalRadical_1
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma one_le_max_abs_of_ne_zero (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma inv_ceil_reciprocal_succ_le (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma one_add_log_le_of_mul_bound (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div h_loc_5194).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem integral_ring_condition : prime_polynomial_hypothesis_3 := by
  intro szp_100 q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ eva_108
    have hb : b ≠ 0 := left_ne_zero_of_mul eva_108
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs_of_ne_zero a b hb) parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ ≤ H ^ (0 : ℝ) * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact one_le_natural_radical_1 _
  · obtain ⟨A', hA', h_loc_17868⟩ := szp_100 q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep exists_weighted_homogeneous_monic_relation H hH hcoeff a b hab eva_108
    have hb : b ≠ 0 := left_ne_zero_of_mul eva_108
    have hM := one_le_max_abs_of_ne_zero a b hb
    have h_loc_1568 := one_le_natural_radical_1 (b * Corollaries_1.differential_exactness f a b).natAbs
    have h_loc_11568 := inv_ceil_reciprocal_succ_le ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with h_arg_14139
    set R := (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ)
    have prime_bound_le : 0 ≤ δ := by positivity
    have h_le_2254 : 0 ≤ Real.log M := Real.log_nonneg hM
    have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_le_6254 : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have h_loc_15062 : 0 ≤ Real.log R := Real.log_nonneg h_loc_1568
    have h_ne_zero_861 : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) h_le_2254
      have h_le_1613 : 0 ≤ A * Real.log H := mul_nonneg h_ne_zero_861 h_le_6254
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with h_loc_15676 | h_loc_18716
      · have h := h_loc_17868 f exists_weighted_homogeneous_monic_relation hsep (Real.log H) hB a b hab eva_108 h_loc_15676
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) h_le_2254
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left h_loc_18716.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (one_add_log_le_of_mul_bound H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [h_arg_14139]; ring
        linarith
    have h_lt_1269 : 0 < M := by linarith
    have h_lt_1015 : 0 < H := by linarith
    have h_lt_205 : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h_lt_1269 _) (mul_pos (Real.rpow_pos_of_pos h_lt_1015 _) h_lt_205),
      Real.log_rpow h_lt_1269, Real.log_mul (Real.rpow_pos_of_pos h_lt_1015 _).ne' h_lt_205.ne', Real.log_rpow h_lt_1015]
    exact key

end w_arith.FinitePolynomialEstimates
