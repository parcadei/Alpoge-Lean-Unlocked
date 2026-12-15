module
public import P.RationalUltrascale_M24752

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.LogExpComparison

open com_125

theorem nat_cast_le_pow_of_two_le_2 {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem pow_le_rpow_mul_1 {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem le_self_rpow_of_le_exp {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have h_loc_12998 : 0 < Θ := by linarith
  have exh_100 : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le h_loc_12998]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos h_loc_12998]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem pow_le_rpow_mul {Θ T : ℝ} (hΘ : 0 ≤ Θ) (adj_101 : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ adj_101 hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem power_scale_parameter_bound {C extend_local_section block_matrix_complexity_bound c m κ : ℕ} (hc : (4 * C + 6) * extend_local_section + 2 * C + 2 * block_matrix_complexity_bound ≤ c) {sc : RationalUltrascale} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (h_le_163 : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((extend_local_section : ℝ) / ε) ^ (2 * m) * sc.T ^ block_matrix_complexity_bound ≤ N₁ ∧
      (N₁ : ℝ) * (extend_local_section : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_local_section) * sc.T ^ (2 * block_matrix_complexity_bound) ≤ q' := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_12998 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_le_1350 : 2 ≤ Θ := by linarith
  have adj_101 : 0 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1335 : sc.T ≤ Θ ^ Θ := le_self_rpow_of_le_exp hΘ h_le_163
  have hc' : ((4 * C + 6) * extend_local_section + 2 * C + 2 * block_matrix_complexity_bound : ℝ) ≤ c := by exact_mod_cast hc
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_mem_400 : (0 : ℝ) ≤ extend_local_section := Nat.cast_nonneg extend_local_section
  have h_loc_4769 : (0 : ℝ) ≤ block_matrix_complexity_bound := Nat.cast_nonneg block_matrix_complexity_bound
  have h_loc_19319 : (extend_local_section : ℝ) ≤ Θ ^ extend_local_section := nat_cast_le_pow_of_two_le_2 h_le_1350 extend_local_section
  constructor
  · have height_ratio_le : (extend_local_section : ℝ) / ε = extend_local_section * Θ ^ C := by
      rw [hε, Real.rpow_neg h_le_3767, div_inv_eq_mul, Real.rpow_natCast]
    have h_ne_zero_861 : 0 ≤ (extend_local_section : ℝ) / ε := by rw [height_ratio_le]; positivity
    have hA : (extend_local_section : ℝ) / ε ≤ Θ ^ (C + extend_local_section) := by
      rw [height_ratio_le, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right h_loc_19319 (by positivity)
    have h1 : ((extend_local_section : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + extend_local_section : ℕ) : ℝ) * (2 * Θ)) :=
      pow_le_rpow_mul_1 h_le_5806 h_ne_zero_861 hA (by push_cast; linarith)
    have h2 : sc.T ^ block_matrix_complexity_bound ≤ Θ ^ ((block_matrix_complexity_bound : ℝ) * Θ) := pow_le_rpow_mul h_le_3767 adj_101 h_le_1335 block_matrix_complexity_bound
    have h_loc_18716 : 2 * (C : ℝ) + 2 * extend_local_section + block_matrix_complexity_bound ≤ c := by nlinarith [mul_nonneg analytic_geometry h_mem_400]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((C + extend_local_section : ℕ) : ℝ) * (2 * Θ) + block_matrix_complexity_bound * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_loc_18716) h_le_3767]
    calc ((extend_local_section : ℝ) / ε) ^ (2 * m) * sc.T ^ block_matrix_complexity_bound
        ≤ Θ ^ (((C + extend_local_section : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((block_matrix_complexity_bound : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg adj_101 _) (Real.rpow_nonneg h_le_3767 _)
      _ = Θ ^ (((C + extend_local_section : ℕ) : ℝ) * (2 * Θ) + block_matrix_complexity_bound * Θ) := (Real.rpow_add h_loc_12998 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_le_5806 parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ ≤ N₁ := hN₁
  · have h_le_3811 : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP h_le_3767]
      linarith
    have g1 : (extend_local_section : ℝ) ^ (2 * m) ≤ Θ ^ ((extend_local_section : ℝ) * (2 * Θ)) :=
      pow_le_rpow_mul_1 h_le_5806 h_mem_400 h_loc_19319 (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * extend_local_section) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * extend_local_section)) :=
      pow_le_rpow_mul_1 h_le_5806 (by positivity) h_le_3811 (by norm_num)
    have lift_compatibility_of_intertwining : sc.T ^ (2 * block_matrix_complexity_bound) ≤ Θ ^ (((2 * block_matrix_complexity_bound : ℕ) : ℝ) * Θ) :=
      pow_le_rpow_mul h_le_3767 adj_101 h_le_1335 _
    have h_loc_18716 : (4 * C + 6) * (extend_local_section : ℝ) + 2 * block_matrix_complexity_bound ≤ c := by linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (extend_local_section : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * extend_local_section) + ((2 * block_matrix_complexity_bound : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_loc_18716) h_le_3767,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) h_mem_400) (sub_nonneg.2 h_le_5806)]
    have hB : (extend_local_section : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_local_section) * sc.T ^ (2 * block_matrix_complexity_bound)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (extend_local_section : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_local_section) * sc.T ^ (2 * block_matrix_complexity_bound)
          ≤ Θ ^ ((extend_local_section : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * extend_local_section))
              * Θ ^ (((2 * block_matrix_complexity_bound : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg h_le_3767 _)) lift_compatibility_of_intertwining
              (pow_nonneg adj_101 _) (mul_nonneg (Real.rpow_nonneg h_le_3767 _) (Real.rpow_nonneg h_le_3767 _))
        _ = Θ ^ ((extend_local_section : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * extend_local_section)
              + ((2 * block_matrix_complexity_bound : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add h_loc_12998, Real.rpow_add h_loc_12998]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_le_5806 parabolic_lie_automorphism_exp_of_nilpotent_ad
    calc (N₁ : ℝ) * (extend_local_section : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_local_section) * sc.T ^ (2 * block_matrix_complexity_bound)
        = N₁ * ((extend_local_section : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_local_section) * sc.T ^ (2 * block_matrix_complexity_bound)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.LogExpComparison

end
