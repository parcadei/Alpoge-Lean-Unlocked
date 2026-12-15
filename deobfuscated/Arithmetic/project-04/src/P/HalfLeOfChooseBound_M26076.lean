import Mathlib

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.NatFinsetSum

theorem half_le_of_choose_bound {n : ℕ} {a d K : ℝ}
    (h : ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * d -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * a) :
    d / 2 ≤ a := by
  have hinv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have exi_115 : ∀ᶠ M : ℕ in atTop, n ≤ M ∧ 1 ≤ M :=
    eventually_atTop.2 ⟨max n 1, fun M hM => ⟨le_of_max_le_left hM, le_of_max_le_right hM⟩⟩
  have height_linear_forms_le : Tendsto (fun M : ℕ => (((M : ℝ) + 1) / M) ^ n) atTop (𝓝 1) := by
    have coefficient_linear_map_3 : Tendsto (fun M : ℕ => 1 + 1 / (M : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have ten_101 := coefficient_linear_map_3.pow n
    rw [one_pow] at ten_101
    refine ten_101.congr' ?_
    filter_upwards [exi_115] with M hM
    have first_period_eq : (M : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
      positivity
    congr 1
    field_simp
  have hei_109 : Tendsto (fun M : ℕ => (1 + (1 - (n : ℝ)) * (1 / (M : ℝ))) ^ n) atTop (𝓝 1) := by
    have coefficient_linear_map_3 : Tendsto (fun M : ℕ => 1 + (1 - (n : ℝ)) * (1 / (M : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (1 - (n : ℝ)))
    simpa using coefficient_linear_map_3.pow n
  have h_mem_1759 : Tendsto (fun M : ℕ => (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hei_109 tendsto_const_nhds ?_ ?_
    · filter_upwards [exi_115] with M hM
      have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM.2
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have key := Nat.pow_le_choose (α := ℝ) n M
      have hcast : (((M + 1 - n : ℕ) : ℝ)) = (M : ℝ) + 1 - n := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast, div_le_iff₀ hfac] at key
      have hbase : 1 + (1 - (n : ℝ)) * (1 / (M : ℝ)) = ((M : ℝ) + 1 - n) / M := by
        field_simp
        ring
      rw [hbase, div_pow, le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] 
      nlinarith [pow_pos h_lt_1269 n]
    · filter_upwards [exi_115] with M hM
      have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM.2
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have key := Nat.choose_le_pow_div (α := ℝ) n M
      rw [le_div_iff₀ hfac] at key
      rw [div_le_one (by positivity)]
      linarith
  have hsum : Tendsto (fun M : ℕ => (∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n)
      atTop (𝓝 0) := by
    have house_zero_2 : Tendsto (fun M : ℕ => (n : ℝ) * (1 / (M : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul (n : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds house_zero_2 ?_ ?_
    · filter_upwards with M
      positivity
    · filter_upwards [exi_115] with M hM
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
      have h_lt_1269 : (0 : ℝ) < M := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h_loc_5629 : ∀ j ∈ Finset.range n, (M.choose j : ℝ) ≤ (M : ℝ) ^ n / M := by
        intro j hj
        have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
        have h1 : (M.choose j : ℝ) ≤ (M : ℝ) ^ j := by
          have := Nat.choose_le_pow_div (α := ℝ) j M
          have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
          calc (M.choose j : ℝ) ≤ (M : ℝ) ^ j / j.factorial := by exact_mod_cast this
            _ ≤ (M : ℝ) ^ j := div_le_self (by positivity) hfac
        have h2 : (M : ℝ) ^ j * M ≤ (M : ℝ) ^ n := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hM1 hj'
        rw [le_div_iff₀ h_lt_1269]
        nlinarith
      calc ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ∑ _j ∈ Finset.range n, (M : ℝ) ^ n / M :=
            Finset.sum_le_sum h_loc_5629
        _ = (n : ℝ) * (1 / (M : ℝ)) * (M : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hlim : Tendsto (fun M : ℕ => (((M : ℝ) + 1) / M) ^ n * a -
      (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
      K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n)) atTop (𝓝 (a - d / 2)) := by
    have := ((height_linear_forms_le.mul_const a).sub (h_mem_1759.mul_const (d / 2))).add (hsum.const_mul K)
    simpa using this
  have house_nonneg_1 : ∀ᶠ M : ℕ in atTop, 0 ≤ (((M : ℝ) + 1) / M) ^ n * a -
      (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
      K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n) := by
    filter_upwards [exi_115] with M hM
    have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM.2
    have h_loc_12930 : (0 : ℝ) < (M : ℝ) ^ n := by positivity
    have hM := h M hM.1
    have heq : (((M : ℝ) + 1) / M) ^ n * a -
        (n.factorial : ℝ) * M.choose n / (M : ℝ) ^ n * (d / 2) +
        K * ((∑ j ∈ Finset.range n, (M.choose j : ℝ)) / (M : ℝ) ^ n) =
        (((M : ℝ) + 1) ^ n * a - ((n.factorial : ℝ) / 2 * M.choose n * d -
          K * ∑ j ∈ Finset.range n, (M.choose j : ℝ))) / (M : ℝ) ^ n := by
      rw [div_pow]
      field_simp
      ring
    rw [heq]
    exact div_nonneg (by linarith) h_loc_12930.le
  have := ge_of_tendsto hlim house_nonneg_1
  linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.NatFinsetSum
