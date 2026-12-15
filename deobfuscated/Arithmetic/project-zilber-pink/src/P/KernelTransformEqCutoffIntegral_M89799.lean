module

public import P.IntegrableOnCutoffTail_M47224

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set analytic_function_regularity

variable {D g : ℝ → ℝ} {L : NNReal} {M : ℝ}

theorem cutoff_integral_identity (hDL : LipschitzWith L D)
    (hD : ∀ v, HasDerivAt D (g v) v) (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) (t : ℝ) :
    translated_weight_sum ![12, -24, 12] ![1, 2, 3] D t =
      4 * D t + ∫ u in Ioi 0, g (t + u) * (4 - continuous_cutoff 0 u) := by
  have hk : translated_weight_sum ![12, -24, 12] ![1, 2, 3] D t =
      ∫ u in Ioi 0, D (t + u) * continuous_weight 0 u := by
    unfold translated_weight_sum
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [exp_sum_eq_continuous_weight (le_of_lt hu), mul_comm]
  rw [hk]
  have first_period_eq : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h_loc_1476 : Continuous fun x => D (t + x) := hDL.continuous.comp (continuous_const.add continuous_id)
  have h_loc_20842 : ∀ u, 0 ≤ u → |D (t + u)| ≤ |D t| + L * u := fun u hu => by
    have h1 := hDL.dist_le_mul (t + u) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu] at h1
    have h2 := abs_sub_abs_le_abs_sub (D (t + u)) (D t)
    linarith
  have hcR : ∀ u, |continuous_cutoff 0 u - 4| ≤ 12 * rexp (-u) := fun u => by
    have h := abs_four_sub_cutoff_le 0 u
    rwa [abs_sub_comm, zero_sub] at h
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => D (t + x)) (g (t + x)) x := fun x _ =>
    (hD (t + x)).comp_const_add t x
  have wed_100 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => continuous_cutoff 0 x - 4) (continuous_weight 0 x) x :=
    fun x _ => (has_deriv_at_cutoff 0 x).sub_const 4
  have huv' : IntegrableOn ((fun x => D (t + x)) * continuous_weight 0) (Ioi 0) := by
    refine integrable_of_linear_exp_bound (A := 12 * |D t|) (B := 12 * L) (ρ := 1) one_pos
      (by positivity) (h_loc_1476.mul (continuous_weight_continuous 0)).aestronglyMeasurable ?_
    intro v wed_100
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := continuous_weight_exp_bounds 0 v
    rw [abs_of_nonneg h0]
    rw [zero_sub] at h1
    calc |D (t + v)| * continuous_weight 0 v ≤ (|D t| + L * v) * (12 * rexp (-v)) :=
          mul_le_mul (h_loc_20842 v wed_100.le) h1 h0 (by positivity)
      _ = (12 * |D t| + 12 * L * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have mem_bot_of_is_algebraic : Continuous fun x => g (t + x) := hg.comp (continuous_const.add continuous_id)
  have hu'v : IntegrableOn ((fun x => g (t + x)) * fun x => continuous_cutoff 0 x - 4) (Ioi 0) := by
    refine integrable_of_linear_exp_bound (A := 12 * M) (B := 0) (ρ := 1) one_pos le_rfl
      (mem_bot_of_is_algebraic.mul ((continuous_cutoff_continuous 0).sub continuous_const)).aestronglyMeasurable ?_
    intro v _
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g (t + v)| * |continuous_cutoff 0 v - 4| ≤ M * (12 * rexp (-v)) :=
          mul_le_mul (hM _) (hcR v) (abs_nonneg _) first_period_eq
      _ = (12 * M + 0 * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have h_zero : Tendsto ((fun x => D (t + x)) * fun x => continuous_cutoff 0 x - 4) (𝓝[>] 0)
      (𝓝 (D t * (0 - 4))) := by
    have hc : Continuous ((fun x => D (t + x)) * fun x => continuous_cutoff 0 x - 4) :=
      h_loc_1476.mul ((continuous_cutoff_continuous 0).sub continuous_const)
    have h := hc.tendsto 0
    have h0 : continuous_cutoff 0 0 = 0 := cutoff_eq_zero_of_le le_rfl
    simp only [Pi.mul_apply, add_zero, h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto ((fun x => D (t + x)) * fun x => continuous_cutoff 0 x - 4) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => (|D t| + L * x) * (12 * rexp (-x))) atTop (𝓝 0) := by
      have e0 := Real.tendsto_exp_neg_atTop_nhds_zero
      have e1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h := (e0.const_mul (12 * |D t|)).add (e1.const_mul (12 * (L : ℝ)))
      simp only [mul_zero, add_zero, pow_one] at h
      exact h.congr fun x => by ring
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (h_loc_20842 x hx) (hcR x) (abs_nonneg _) (by positivity)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu wed_100 huv' hu'v h_zero h_infty
  beta_reduce at h
  rw [h]
  have hneg : ∫ u in Ioi (0 : ℝ), g (t + u) * (4 - continuous_cutoff 0 u) =
      -∫ u in Ioi (0 : ℝ), g (t + u) * (continuous_cutoff 0 u - 4) := by
    rw [← integral_neg]
    congr 1
    funext u
    ring
  rw [hneg]
  ring

theorem kernel_transform_eq_cutoff_integral (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    translated_weight_sum ![12, -24, 12] ![1, 2, 3] D t =
      4 * D 0 + ∫ v in Ioi 0, g v * (4 - continuous_cutoff t v) := by
  rw [cutoff_integral_identity hDL hD hg hM t, integral_cutoff_split hg hM ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hg.intervalIntegrable 0 t)]
  ring

theorem cutoff_difference_polynomial_identity (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (h_loc_16547 : t ≤ t') :
    translated_weight_sum ![12, -24, 12] ![1, 2, 3] D t' - translated_weight_sum ![12, -24, 12] ![1, 2, 3] D t =
      ∫ v in Ioi 0, g v * (continuous_cutoff t v - continuous_cutoff t' v) := by
  rw [kernel_transform_eq_cutoff_integral hDL hD hg hM (ht.trans h_loc_16547), kernel_transform_eq_cutoff_integral hDL hD hg hM ht,
    add_sub_add_left_eq_sub, ← integral_sub (integrable_on_cutoff_tail hg hM t' 0)
      (integrable_on_cutoff_tail hg hM t 0)]
  congr 1
  funext v
  ring

theorem integral_cutoff_sub {t t' : ℝ} (ht : 0 ≤ t) (h_loc_16547 : t ≤ t') :
    ∫ v in Ioi 0, (continuous_cutoff t v - continuous_cutoff t' v) = 4 * (t' - t) := by
  have h1 : ∀ v, |(fun _ : ℝ => (1 : ℝ)) v| ≤ 1 := fun v => by simp
  have hc : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have e := fun T (hT : 0 ≤ T) => integral_cutoff_split hc h1 hT
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at e
  have hi := fun T => integrable_on_cutoff_tail hc h1 T 0
  simp only [one_mul] at hi
  calc ∫ v in Ioi 0, (continuous_cutoff t v - continuous_cutoff t' v)
      = ∫ v in Ioi 0, ((4 - continuous_cutoff t' v) - (4 - continuous_cutoff t v)) := by
        congr 1
        funext v
        ring
    _ = (∫ v in Ioi 0, (4 - continuous_cutoff t' v)) - ∫ v in Ioi 0, (4 - continuous_cutoff t v) :=
        integral_sub (hi t') (hi t)
    _ = 4 * (t' - t) := by
        rw [e t' (ht.trans h_loc_16547), e t ht]
        ring

end com_125
