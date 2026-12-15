module
public import P.RationalUltrascale_M24752
public import P.NegMulErrorBound_M48366
public import P.AdmissibleScaleOfLe_M44134

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.LogarithmicGrowth_1

open com_125

theorem scale_sq_le_beta {c₀ : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_loc_2635 : FiniteMeasureScaleBounds c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.linear_count_le_log_cube
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.hundred_le_thirtieth_power]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (h_loc_2635.1.2.trans (sc.tau_eq_1.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.beta_condition (by positivity)).1 hinv

theorem admissible_scale_of_growth {c₀ c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hcc : c' ≤ c) (h_loc_2635 : FiniteMeasureScaleBounds c₀ sc g)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hW : AdmissibleScale c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    AdmissibleScale c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) (scale_sq_le_beta h_loc_2635)
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : 1 ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  exact ⟨ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales.admissible_scale_of_le hcc hW, (pow_le_pow_right₀ h_mem_2083 hcc).trans hG,
    (pow_le_pow_right₀ continuous_matrix_eq hcc).trans hΛ⟩

theorem ball_radius_scale_bound {c₀ : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_loc_2635 : FiniteMeasureScaleBounds c₀ sc g) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := scale_sq_le_beta h_loc_2635
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hne_106 : 0 < sc.G := by linarith [sc.cubic_splitting_bound]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_condition.le parabolic_lie_automorphism_exp_of_nilpotent_ad
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans h_loc_22470).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem scale_le_exp_of_log_le {c₀ : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h_loc_2635 : FiniteMeasureScaleBounds c₀ sc g) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Θ : ℝ}
    (h_mem_2083 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) (scale_sq_le_beta h_loc_2635)
  have hpos : 0 < g.β * sc.T := mul_pos g.beta_condition (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 h_mem_2083
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
  linarith

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.LogarithmicGrowth_1

end
