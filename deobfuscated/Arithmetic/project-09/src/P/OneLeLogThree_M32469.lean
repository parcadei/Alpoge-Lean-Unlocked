import P.MemSupMultiplesIff_M70776

noncomputable section
namespace w_arith.E.FlatUltrafilterModel

theorem sq_le_exp_of_nonneg (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem pow_le_exp_of_four_mul_sq_le (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have exc_101 : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp exc_101
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have matrix_comparison_of_local_data : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ matrix_comparison_of_local_data]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (sq_le_exp_of_nonneg _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem log_exp_estimate_2 : variable_specialization_condition := by
  intro M n J blo_104
  have h_loc_21996 : (3 : ℝ) ^ permutation_bound_condition M n ≤ J := by
    have h := blo_104
    unfold SubmoduleExpr at h
    push_cast at h
    exact h
  have h_loc_7132 : 0 < J := lt_of_lt_of_le (by positivity) h_loc_21996
  have h_le_2791 := one_le_log_three
  have h_loc_18331 : (permutation_bound_condition M n : ℝ) = (modular_index_bound M n : ℝ) ^ 2 + 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 + (prime_level_bound M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [permutation_bound_condition]; push_cast; ring
  have h_le_6537 : (permutation_bound_condition M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ permutation_bound_condition M n) ≤ Real.log J := Real.log_le_log (by positivity) h_loc_21996
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ permutation_bound_condition M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log h_loc_7132).symm
  have hK2 : (0 : ℝ) ≤ (modular_index_bound M n : ℝ) ^ 2 := by positivity
  have thr_100 : (0 : ℝ) ≤ 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 := by positivity
  have analytic_geometry : (0 : ℝ) ≤ (prime_level_bound M n : ℝ) := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have adj_101 : adjoint_relation_of_local_coordinates ≤ Real.log J := by unfold adjoint_relation_of_local_coordinates; linarith
  have h_loc_8855 : (10 : ℝ) ^ 30 ≤ Real.log J := adj_101
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ Real.log J := by linarith
  have h_le_5467 : Real.log J ^ modular_index_bound M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact pow_le_exp_of_four_mul_sq_le _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ modular_index_bound M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations ha) h_le_5467
  have hbc : auxiliary_coefficient_bound M n * bounded_projection_weight n ≤ modular_index_bound M n := by unfold modular_index_bound; omega
  have hCK : prime_level_bound M n ≤ modular_index_bound M n := by unfold modular_index_bound; omega
  have h_le_7069 : 10 * (auxiliary_coefficient_bound M n + 30) ≤ modular_index_bound M n := by unfold modular_index_bound; omega
  refine ⟨adj_101, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have h_loc_22886 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ auxiliary_coefficient_bound M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ mem_sup_multiples_iff M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold auxiliary_coefficient_bound; omega
  have h_monic_27 : (M : ℝ) ≤ (mem_sup_multiples_iff M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (mem_sup_multiples_iff M n : ℝ) := Nat.cast_nonneg _
  have h_le_8669 : (mem_sup_multiples_iff M n : ℝ) ≤ 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (mem_sup_multiples_iff M n : ℝ)]
  have h_loc_16547 : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, h_loc_22886, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ h_le_7069⟩

end w_arith.E.FlatUltrafilterModel
