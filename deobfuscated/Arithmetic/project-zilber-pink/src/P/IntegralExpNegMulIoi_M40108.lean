module

public import P.IntegrableOfLinearExpBound_M03241

@[expose] public section

namespace com_125.analytic_function_regularity

open Real MeasureTheory Filter Topology

noncomputable def real_scale_transform (r : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * D (t + u)

theorem integral_exp_neg_mul_ioi {r : ℝ} (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) = 1 / r := by
  have h := integral_exp_mul_Ioi (show -r < 0 by linarith) 0
  rw [mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

theorem integrable_on_exp_shift {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) :
    IntegrableOn (fun u => rexp (-r * u) * D (t + u)) (Set.Ioi 0) := by
  have h_loc_1476 := hD.continuous
  refine integrable_of_linear_exp_bound (A := ‖D 0‖ + L * t) (B := L) hr L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun u hu => ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := norm_le_lipschitz_at_zero hD (by linarith : 0 ≤ t + u)
  calc rexp (-r * u) * ‖D (t + u)‖ ≤ rexp (-r * u) * (‖D 0‖ + L * (t + u)) := by gcongr
    _ = (‖D 0‖ + L * t + L * u) * rexp (-r * u) := by ring

theorem profile_dist_le_div_radius {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t t' : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (real_scale_transform r D t) (real_scale_transform r D t') ≤ L / r * dist t t' := by
  unfold real_scale_transform
  rw [dist_eq_norm, ← integral_sub (integrable_on_exp_shift hD hr ht)
    (integrable_on_exp_shift hD hr ht')]
  calc ‖∫ u in Set.Ioi (0 : ℝ), (rexp (-r * u) * D (t + u) - rexp (-r * u) * D (t' + u))‖
      ≤ ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * (L * dist t t') := by
        refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hr).mul_const _)
          (Eventually.of_forall fun u => ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        have h1 := hD.dist_le_mul (t + u) (t' + u)
        rwa [dist_add_right, dist_eq_norm] at h1
    _ = L / r * dist t t' := by
        rw [integral_mul_const, integral_exp_neg_mul_ioi hr]
        ring

theorem tendsto_weighted_integral_div_rate {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r c : ℝ}
    (hr : 0 < r) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (real_scale_transform r D) atTop (𝓝 (c / r)) := by
  have h_loc_1476 := hD.continuous
  obtain ⟨M, hM⟩ := bounded_on_nonneg_of_tendsto h_loc_1476 hc
  have hlim : ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * c = c / r := by
    rw [integral_mul_const, integral_exp_neg_mul_ioi hr]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => rexp (-r * u) * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun u => rexp (-r * u) * D (t + u)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hu' : (0 : ℝ) < u := hu
    gcongr
    exact hM _ (by linarith)
  · exact (exp_neg_integrableOn_Ioi 0 hr).mul_const M
  · exact Eventually.of_forall fun u =>
      (hc.comp (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul _

end com_125.analytic_function_regularity
