module

public import P.IntegrableOnMulExpNeg_M35344

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology analytic_function_regularity

noncomputable def translated_weight_sum {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem weighted_measure_clamp {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    translated_weight_sum a r D t = translated_weight_sum a r (fun v => D (max v 0)) t := by
  unfold translated_weight_sum
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem weighted_measure_eq_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    translated_weight_sum a r D t = ∑ k, a k * real_scale_transform (r k) D t := by
  unfold translated_weight_sum real_scale_transform
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrable_on_exp_shift hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem lipschitz_on_nonneg {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (translated_weight_sum a r D) (Set.Ici 0) := by
  have hL := lipschitz_max_zero_extend hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, weighted_measure_clamp a r D ht, weighted_measure_clamp a r D ht',
    weighted_measure_eq_sum hr hL ht, weighted_measure_eq_sum hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact profile_dist_le_div_radius hL (hr k) ht ht'

theorem tendsto_weighted_transform {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (translated_weight_sum a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitz_max_zero_extend hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v wed_100 => by simp only [max_eq_left wed_100])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_weighted_integral_div_rate hL (hr k) hc').const_mul (a k)
  have com_102 : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [com_102]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [weighted_measure_clamp a r D ht, weighted_measure_eq_sum hr hL ht]

theorem laplace_weighted_transform {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (translated_weight_sum a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitz_max_zero_extend hD
  have h_loc_18705 : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t ∈ Set.Ioi (0 : ℝ), (translated_weight_sum a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((real_scale_transform (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [weighted_measure_clamp a r D ht'.le, weighted_measure_eq_sum hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi exists_ad_nilpotent_eigenvector_of_row_pairings, integral_finsetSum _ fun k _ =>
    (integrable_laplace_weighted_integral hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, laplace_transform_weighted_integral hL (hr k) hs (hsr k), h_loc_18705 s, h_loc_18705 (r k)]
  ring

end com_125
