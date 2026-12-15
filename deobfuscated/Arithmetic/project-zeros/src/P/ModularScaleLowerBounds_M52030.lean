module

public import P.EqZeroOfGridVanishing_M91130

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2.FiniteWeight_1

open com_125

theorem modular_scale_lower_bounds {ce C c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h η ε Θ : ℝ} {m κ kl linear_approximation_filter N R : ℕ}
    (hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (nonnegative_scale_2 h : ℝ) ∧ (nonnegative_scale_2 h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (ChainMatrixConditions cf : ℕ) (β : ℝ), ChainMatrixConditions ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (ChainMatrixConditions : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.exists_normal_closure_valuations
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_loc_22210
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have hh : 0 < h := hS.hh
  have polynomial_relation_iff : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ pol_110 (by omega : 2 ≤ c)).trans hs.scale_pow_le_2
  have h_loc_2794 : sc.T ≤ h := by nlinarith
  have h_loc_16353 : h ≤ h * sc.T := by nlinarith
  have h_le_8715 : 100 * h ≤ h * sc.T := by nlinarith
  have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith
  have h_le_5299 : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ h_loc_7722 hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_loc_2689 : sc.lo ≤ sc.Y := le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2
  have h_le_7130 : (h * sc.T) ^ c ≤ sc.Y := hs.lower_scale_ge.trans h_loc_2689
  have hY : h * sc.T ≤ sc.Y := h_le_5299.trans h_le_7130
  have h_le_6454 : 1 ≤ sc.Y := by linarith
  have h_mem_1528 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.one_le_parameter
  have h_loc_13118 : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ h_le_6454 hn1
  have h_ne_zero_861 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_mem_1528.le _
  have hG : h * sc.T ≤ sc.G := h_le_5299.trans hs.bound_eq_trans
  have h_le_6588 : h ≤ sc.G := h_loc_16353.trans hG
  have h_le_50 : (100 : ℝ) ≤ sc.G := h_loc_22210.trans sc.cubic_splitting_bound
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 hc).trans hS.finite_family_condition_35
  have theta_pow_le_scale_1 : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ h_le_5806 hc1 : Θ ≤ Θ ^ c).trans hS.finite_family_condition_35
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_le_3767 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_le_3767 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le h_loc_18456
  have h_loc_3391 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ h_le_3767
    nlinarith
  have h_le_5584 : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos h_mem_1528 (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (nonnegative_scale_2 h : ℝ) = 2 / 5 * h := by
    unfold nonnegative_scale_2
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.log_eq
    nlinarith
  · have hm := hS.log_eq
    have hk := hS.local_log_condition
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_le_3767
    linarith
  · have hτ : 0 < sc.τ := sc.tau_pos
    have h_cont_91 : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.scale_mul_inv_le_tau hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ h_le_6454 (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left h_cont_91 h_ne_zero_861
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le h_ne_zero_861)
    have projection_eq_of_bracket_eq_zero : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left h_le_5584 hτ.le
    rw [hsplit] at projection_eq_of_bracket_eq_zero
    nlinarith [p1, p2, projection_eq_of_bracket_eq_zero]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have bracket_quadratic_form_le : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_le_6588 (sq_nonneg sc.G)
      have spe_100 : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [spe_100]
      exact this
    have definable_formula_exists_arrays : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have h_loc_23369 : (κ : ℝ) ≤ sc.G := hS.local_log_condition.trans (theta_pow_le_scale_1.trans sc.cubic_splitting_bound)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul h_loc_23369 (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro ChainMatrixConditions cf β hCf hcf hβ h_le_8096
    have h_loc_13304 : (ChainMatrixConditions : ℝ) ≤ sc.Y := by
      have : (ChainMatrixConditions : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.finite_weight_condition_5]
    have integral_finset : (ChainMatrixConditions : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_13304 m).trans (pow_le_pow_right₀ h_le_6454 hS.nat_abs_le_level_bound)
    have h_loc_7584 : 0 ≤ β * sc.T := mul_nonneg hβ.le adj_101.le
    have h_mem_2083 : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_le_8096 adj_101.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ h_loc_7584 hb).trans (one_le_pow₀ h_loc_7722)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ h_loc_7584 h_mem_2083 c)
    have h_mem_2364 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (h_le_7130.trans h_loc_13118)
    calc (ChainMatrixConditions : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right integral_finset h_ne_zero_861) h_mem_2364 (pow_nonneg h_loc_7584 _) (mul_nonneg h_ne_zero_861 h_ne_zero_861)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := h_le_5584

end ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2.FiniteWeight_1
