module
public import P.NegMulErrorBound_M48366
public import P.Eval2PderivSumSmulMap_M00513

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeReal_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem exists_moment_error_exponent (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : RationalUltrascale) (M r N : ℕ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 100 ≤ Θ → Θ ^ c ≤ sc.T → (M : ℝ) ≤ Θ → r + 1 ≤ M → N ≤ M →
    4 * (((r : ℝ) + 1) * r * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt N) +
        8 * ((r : ℝ) + 1) * r * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤
      Θ ^ (-A) * Real.sqrt M / 10 := by
  classical
  refine ⟨243 * (⌈A⌉₊ + 6), ?_⟩
  intro c hc Θ sc M r N h_loc_22471 hΘ h_loc_18456 h_loc_20499 hrM hNM
  set a := ⌈A⌉₊ with h_arg_1638
  set K := a + 6 with h_arg_5142
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_loc_22471.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_3767 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_le_5806
  have hc1 : 1 ≤ c := le_trans (by omega) hc
  set u := (Θ ^ K)⁻¹ with h_arg_6372
  have hu0 : 0 ≤ u := by positivity
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) h_loc_18456
  have ten_101 : ∀ k, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_le_5806 hk) h_loc_18456
  have h_loc_19580 : Θ ^ K ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h := ten_101 (K * 243) (by omega)
    rw [pow_mul] at h
    calc Θ ^ K = ((Θ ^ K) ^ 243) ^ (((243 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have h_le_2983 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ u := by
    have e : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (sc.T ^ (((243 : ℕ) : ℝ)⁻¹))⁻¹ := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [Real.rpow_neg adj_101.le]
      norm_num
    rw [e]
    exact inv_anti₀ (by positivity) h_loc_19580
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ u := by
    refine le_trans ?_ h_le_2983
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_lt_922 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_12676 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_23 : sc.T⁻¹ ≤ u ^ 2 := by
    have h := ten_101 (K * 2) (by omega)
    rw [h_arg_6372, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) h
  have h_loc_11725 : (M : ℝ) ≤ sc.T := h_loc_20499.trans theta_pow_le_scale_1
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_loc_23778 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    unfold int_to_lex_product
    have h1 : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T⁻¹ := by
      rw [← Real.rpow_mul adj_101.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h3 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
      rw [Real.rpow_neg adj_101.le]
      norm_cast
    have h2 : sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
      rw [h3]
      have hp : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
      calc (sc.T ^ 3)⁻¹ * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ (sc.T ^ 3)⁻¹ * (sc.T * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h_loc_11725 h_loc_23778 hp adj_101.le) (by positivity)
        _ = sc.T⁻¹ := by field_simp
    have h4 : 3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤
        4 * sc.T⁻¹ := by linarith
    have h5 : Real.sqrt (4 * sc.T⁻¹) ≤ 2 * u := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have abv_100 : Real.sqrt sc.T⁻¹ ≤ u := (Real.sqrt_le_sqrt h_loc_23).trans_eq (Real.sqrt_sq hu0)
      linarith
    exact (Real.sqrt_le_sqrt h4).trans h5
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hr : (r : ℝ) + 1 ≤ M := by exact_mod_cast hrM
  have hP : ((r : ℝ) + 1) * r ≤ Θ ^ 2 := by
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hP0 : (0 : ℝ) ≤ ((r : ℝ) + 1) * r := by positivity
  have hsN : Real.sqrt N ≤ Θ := by
    have hN : (N : ℝ) ≤ Θ ^ 2 := by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      nlinarith
    exact (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_sq h_le_3767.le)
  have t1 : ((r : ℝ) + 1) * r * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt N) ≤ Θ ^ 2 * (u * Θ) :=
    mul_le_mul hP (mul_le_mul he1 hsN (Real.sqrt_nonneg _) hu0) (by positivity) (by positivity)
  have t2 : 8 * ((r : ℝ) + 1) * r * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 8 * Θ ^ 2 * (2 * u) := by
    have e : 8 * ((r : ℝ) + 1) * r * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) =
        8 * (((r : ℝ) + 1) * r) * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hk matrix_comparison_of_local_data (by positivity)
  have h_loc_3391 : (720 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have wed_100 : (Θ ^ 3)⁻¹ ≤ 1 / 720 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact h_loc_3391
  have huv : u = (Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹) := by
    rw [h_arg_6372, h_arg_5142, show a + 6 = a + 3 + 3 by omega, pow_add, pow_add, mul_inv, mul_inv, mul_assoc]
  have hwa : 0 ≤ (Θ ^ a)⁻¹ := by positivity
  have height_cons_one_le_sum : 0 ≤ (Θ ^ 3)⁻¹ := by positivity
  have h_loc_14068 : Θ ^ 3 * (Θ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hL : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ (Θ ^ a)⁻¹ / 10 := by
    have h2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have h1 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_le_5806
    have hb : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ 72 * Θ ^ 3 * u := by
      have e : Θ ^ 2 * (u * Θ) = Θ ^ 3 * u := by ring
      rw [e]
      nlinarith
    refine hb.trans ?_
    rw [huv]
    have e2 : 72 * Θ ^ 3 * ((Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹)) =
        72 * (Θ ^ a)⁻¹ * (Θ ^ 3 * (Θ ^ 3)⁻¹) * (Θ ^ 3)⁻¹ := by ring
    rw [e2, h_loc_14068]
    nlinarith
  have hR : (Θ ^ a)⁻¹ / 10 ≤ Θ ^ (-A) * Real.sqrt M / 10 := by
    have hA : A ≤ (a : ℝ) := Nat.le_ceil A
    have h1 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg h_le_3767.le]
      exact Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
    have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hr
    have h2 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
    have h3 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) * Real.sqrt M :=
      le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
    linarith
  have hsum : 4 * (((r : ℝ) + 1) * r * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt N) +
      8 * ((r : ℝ) + 1) * r * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤
      4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) := by linarith
  exact (hsum.trans hL).trans hR

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeReal_1
