module
public import P.GlobalArithmeticCondition_M17286
public import P.CurveNumberFieldConditionHolds_M21972
public import P.AnalyticWeierstrassConditionHolds_M10162
public import P.WeierstrassAnalyticity_M29441

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real CongruenceSubgroup

private lemma size_root_mono {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : sizeRoot_1 ε K T ≤ sizeRoot_1 ε K N := by
  unfold sizeRoot_1
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma size_root_nonneg_1 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ sizeRoot_1 ε K T := by
  unfold sizeRoot_1
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma log_size_root_comparison {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (h_le_5949 : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * sizeRoot_1 ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * sizeRoot_1 ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_le_1146 : (T : ℝ) ≤ N := by exact_mod_cast h_le_5949
  have exh_100 : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) h_le_1146
  have h_loc_3903 : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := size_root_mono hε hε' hK h_le_1146
  have hs0 := size_root_nonneg_1 (ε := ε) hK T
  gcongr

theorem size_root_estimate : global_analytic_condition := by
  intro h_loc_14658 h_arg_10203 h_arg_4816 ε K hε hε' hK h_loc_4785 W hΔ stable_subspace_of_commuting_span N hN
  obtain ⟨L, M, f, c, D, hW, h_loc_11725, hc, hP, hD, h_le_3096⟩ :=
    weierstrass_arithmetic_condition_33 h_arg_4816 ε K hε hε' hK h_loc_4785 W hΔ stable_subspace_of_commuting_span
  obtain ⟨hN1, h_le_5949⟩ := h_loc_14658 W hΔ stable_subspace_of_commuting_span
  have h_loc_17465 := h_arg_10203 W hΔ stable_subspace_of_commuting_span
  rw [← hN] at hN1 h_le_5949 h_loc_17465
  have hE : weierstrass_coefficient_condition_1 W (W.baseChange ℚ).LFunction := weierstrass_analyticity W hΔ stable_subspace_of_commuting_span
  have h_le_1485 : weierstrass_conductor_1 W ∣ M := weierstrass_analytic_criterion_1 W M f _ hΔ hE hW.2.2.2.2
  have pol_110 : 1 ≤ weierstrass_conductor_1 W := Nat.pos_of_dvd_of_pos h_le_5949 hN1
  exact ⟨L, M, f, c, D, hW, h_loc_11725.trans (mul_dvd_mul_left 1728 h_le_5949),
    h_loc_17465.trans (mul_dvd_mul_left 1728 h_le_1485), hc, hP, hD,
    h_le_3096.trans (log_size_root_comparison hε hε' hK pol_110 (Nat.le_of_dvd hN1 h_le_5949))⟩
end Corollaries_1
