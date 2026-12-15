module
public import P.IterationBound_M55102
public import P.RepresentsAnalyticFunctionOfHasSum_M54962

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem weierstrass_analytic_measure : curve_integrability_condition := by
  intro C hC h_loc_22808 h_loc_6248 hLP h_le_822 h_mem_2304 h_loc_20711
  obtain ⟨U, b', dedekind_valuation, double_le_scaled_pow, h_loc_369, h_loc_13516⟩ := hLP
  have projective_scalar_extension : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left projective_scalar_extension
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_le_6454 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_le_7617 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_le_6454).trans projective_scalar_extension))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_le_7617)
    refine h_loc_20711 C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact meromorphic_reduction_1.analytic_on_ball_of_has_sum ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_le_1400 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_le_822 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_le_1400
  obtain ⟨Y, h_mem_1528, h_le_6454, h_loc_22259⟩ := exists_q_polynomial_nonvanishing M hM B hB0
  have h_lt_1171 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_1528
  obtain ⟨K₀, hK₀, hK⟩ := exists_uniform_horizontal_bound M hM Y h_lt_1171 B
    fun τ hτ ↦ (h_loc_22259 τ hτ).2
  obtain ⟨complex_transform_relation, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨matrix_action_bound, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine h_loc_20711 C hC M m Y (log 3 + 2 * log m + 2 * log (max complex_transform_relation 1 ^ m * max matrix_action_bound 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_mem_1528 h_le_6454 fun D hD ↦ ?_
  have key := meromorphic_reduction_1.meromorphic_fourier_family_estimate h_loc_22808 h_loc_6248 h_mem_2304 (C : ℝ) U b' dedekind_valuation double_le_scaled_pow h_loc_369 h_loc_13516 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y h_mem_1528 h_le_6454 K₀ hK₀ hK (max complex_transform_relation 1) (max matrix_action_bound 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end Corollaries_1
