module
public import P.SphereAbsSubsetUnitBall_M03118
public import P.VolumeHyperbolicBall_M98414
import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory Set

private lemma polar_eq_circle_map (r θ : ℝ) :
    (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = circleMap 0 r θ := by
  rw [circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma lintegral_ball_le_polar (R : ℝ) (g : ℂ → ENNReal) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, g w ≤
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * (Metric.ball (0 : ℂ) R).indicator g (circleMap 0 r θ) := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans_eq ?_
  simp only [Complex.polarCoord_symm_apply, polar_eq_circle_map, smul_eq_mul]

private lemma lintegral_ball_eq_polar (R : ℝ) {g : ℂ → ENNReal} (hg : Measurable g) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, g w =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * (Metric.ball (0 : ℂ) R).indicator g (circleMap 0 r θ) := by
  have hc : Continuous fun p : ℝ × ℝ ↦
      (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by fun_prop
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [Complex.polarCoord_symm_apply, polar_eq_circle_map, smul_eq_mul]
  · refine Measurable.aemeasurable ?_
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    exact measurable_fst.ennreal_ofReal.mul
      ((hg.indicator Metric.isOpen_ball.measurableSet).comp hc.measurable)

private lemma truncated_series_seminorm_nonneg (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : 0 ≤ truncated_series_seminorm k F ζ :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)

private lemma neg_log_disk_factor_le_log_cosh {ρ r : ℝ} (hr : 0 ≤ r) (h_loc_5812 : r < Real.tanh (ρ / 2)) :
    -Real.log (1 - r ^ 2) ≤ 2 * Real.log (Real.cosh (ρ / 2)) := by
  have h_le_7268 := Real.cosh_pos (ρ / 2)
  have h1 : 1 - Real.tanh (ρ / 2) ^ 2 = (Real.cosh (ρ / 2))⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq (ρ / 2)]
  have h2 : (Real.cosh (ρ / 2))⁻¹ ^ 2 ≤ 1 - r ^ 2 := by
    rw [← h1]
    nlinarith [pow_le_pow_left₀ hr h_loc_5812.le 2]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_inv] at h3
  push_cast at h3
  linarith

private lemma lintegral_series_seminorm_le {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {k : ℝ} (hk : 0 ≤ k) {z : ℍ} (hz : F z ≠ 0) {ρ S : ℝ}
    (hρ : 0 < ρ) (hS0 : 0 ≤ S) (hS : ∀ ζ ∈ Metric.ball z ρ, truncated_series_seminorm k F ζ ≤ Real.exp S) :
    ∫⁻ ζ in Metric.ball z ρ, ENNReal.ofReal (S - Real.log (truncated_series_seminorm k F ζ)) ≤
      ENNReal.ofReal ((S - Real.log (truncated_series_seminorm k F z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2)) := by
  have h_le_1400 : Real.tanh (ρ / 2) < 1 := Real.tanh_lt_one _
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)),
      ofComplex (upper_half_plane_factor z w) ∈ Metric.ball z ρ := by
    intro w hw
    have h := Set.mem_image_of_mem (upper_half_plane_factor z) hw
    rw [image_disc_eq_hyperbolic_ball z ρ] at h
    obtain ⟨ζ, hζ, he⟩ := h
    rw [← he, ofComplex_apply]
    exact hζ
  have h_loc_20176 : ∀ ζ ∈ Metric.ball z ρ, Real.log (truncated_series_seminorm k F ζ) ≤ S := by
    intro ζ hζ
    rcases (truncated_series_seminorm_nonneg k F ζ).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hS0
    · exact (Real.log_le_log h (hS ζ hζ)).trans (Real.log_exp S).le
  have h_loc_23179 : ∀ r θ : ℝ, 0 < r →
      (circleMap 0 r θ ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)) ↔ r < Real.tanh (ρ / 2)) := by
    intro r θ hr
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
  have h_loc_13822 := h_loc_20176 z (Metric.mem_ball_self hρ)
  have analytic_geometry : 0 ≤ S - Real.log (truncated_series_seminorm k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)) := by
    have := Real.log_nonneg (Real.one_le_cosh (ρ / 2))
    nlinarith
  have h_loc_16330 : ∀ r, 0 < r → r < Real.tanh (ρ / 2) →
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
          (S - Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z (circleMap 0 r θ))))) ≤
        ENNReal.ofReal (2 * Real.pi *
          (S - Real.log (truncated_series_seminorm k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)))) := by
    intro r hr h_loc_5812
    have hr1 : r < 1 := h_loc_5812.trans h_le_1400
    have h_loc_11844 := circle_average_log_seminorm hF k z hr.le hr1
    have hper : Function.Periodic
        (fun θ ↦ S - Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z (circleMap 0 r θ)))))
        (2 * Real.pi) := fun θ ↦ by simp only [periodic_circleMap 0 r θ]
    have hint : IntervalIntegrable
        (fun θ ↦ S - Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z (circleMap 0 r θ)))))
        volume 0 (0 + 2 * Real.pi) := by
      rw [zero_add]
      exact intervalIntegrable_const.sub h_loc_11844
    have hint' := hper.intervalIntegrable Real.two_pi_pos.ne' hint (-Real.pi) Real.pi
    have hnn : ∀ θ : ℝ,
        0 ≤ S - Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z (circleMap 0 r θ)))) := by
      intro θ
      exact sub_nonneg.2 (h_loc_20176 _ (hmem _ ((h_loc_23179 r θ hr).2 h_loc_5812)))
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).1 hint')
      (Filter.Eventually.of_forall hnn)]
    apply ENNReal.ofReal_le_ofReal
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi, hshift,
      intervalIntegral.integral_sub intervalIntegrable_const h_loc_11844, intervalIntegral.integral_const]
    have h_loc_3284 := log_seminorm_mean_bound hF k hz hr.le hr1
    rw [Real.circleAverage_def, smul_eq_mul] at h_loc_3284
    have exh_100 := neg_log_disk_factor_le_log_cosh hr.le h_loc_5812
    have hpos := Real.two_pi_pos
    set J := ∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z (circleMap 0 r θ))))
    have blo_104 : J = 2 * Real.pi * ((2 * Real.pi)⁻¹ * J) := by field_simp
    rw [smul_eq_mul, sub_zero, blo_104]
    nlinarith [mul_le_mul_of_nonneg_left exh_100 hk]
  set C := S - Real.log (truncated_series_seminorm k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)) with hC
  have hball := lintegral_ball_eq_disk_integral z ρ
    (fun ζ ↦ ENNReal.ofReal (S - Real.log (truncated_series_seminorm k F ζ)))
  have hvol := lintegral_ball_eq_disk_integral z ρ (fun _ ↦ 1)
  simp only [mul_one, setLIntegral_one, volume_hyperbolic_ball z hρ] at hball hvol
  rw [lintegral_ball_eq_polar _
    (by fun_prop : Measurable fun w : ℂ ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2))] at hvol
  rw [hball, ENNReal.ofReal_mul analytic_geometry, hvol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_ball_le_polar _ _).trans
    (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_)
  rw [mem_Ioi] at hr
  rcases lt_or_ge r (Real.tanh (ρ / 2)) with h_loc_5812 | h_loc_5812
  · have hind : ∀ (θ : ℝ) (f : ℂ → ENNReal),
        (Metric.ball (0 : ℂ) (Real.tanh (ρ / 2))).indicator f (circleMap 0 r θ) =
          f (circleMap 0 r θ) := fun θ f ↦ indicator_of_mem ((h_loc_23179 r θ hr).2 h_loc_5812) f
    simp only [hind, norm_circleMap_zero, abs_of_pos hr, ← mul_assoc]
    rw [lintegral_const_mul' _ _ (by finiteness), setLIntegral_const, Real.volume_Ioo]
    calc _ ≤ ENNReal.ofReal r * ENNReal.ofReal (4 / (1 - r ^ 2) ^ 2) *
          ENNReal.ofReal (2 * Real.pi * C) := by
          gcongr
          exact h_loc_16330 r hr h_loc_5812
      _ = _ := by
          rw [ENNReal.ofReal_mul Real.two_pi_pos.le, show Real.pi - -Real.pi = 2 * Real.pi by ring]
          ring
  · have hind : ∀ (θ : ℝ) (f : ℂ → ENNReal),
        (Metric.ball (0 : ℂ) (Real.tanh (ρ / 2))).indicator f (circleMap 0 r θ) = 0 :=
      fun θ f ↦ indicator_of_notMem (fun h ↦ (h_loc_23179 r θ hr).1 h |>.not_ge h_loc_5812) f
    simp only [hind, mul_zero, lintegral_zero]
    exact zero_le

theorem lintegral_log_seminorm_le {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {k : ℝ} (hk : 0 ≤ k) {z : ℍ} (hz : F z ≠ 0) {ρ S : ℝ}
    (hρ : 0 < ρ) (hS : ∀ ζ ∈ Metric.ball z ρ, truncated_series_seminorm k F ζ ≤ Real.exp S) :
    ∫⁻ ζ in Metric.ball z ρ, ENNReal.ofReal (S - Real.log (truncated_series_seminorm k F ζ)) ≤
      ENNReal.ofReal ((S - Real.log (truncated_series_seminorm k F z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2)) := by
  rcases le_or_gt 0 S with hS0 | hS0
  · exact lintegral_series_seminorm_le hF hk hz hρ hS0 hS
  set c : ℂ := (Real.exp (-S) : ℂ) with hc
  have uniform_point_valuation_bound : ‖c‖ = Real.exp (-S) := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : ∀ ζ, truncated_series_seminorm k (c • F) ζ = Real.exp (-S) * truncated_series_seminorm k F ζ := by
    intro ζ
    simp only [truncated_series_seminorm, Pi.smul_apply, smul_eq_mul, norm_mul, uniform_point_valuation_bound]
    ring
  have exh_100 : ∀ ζ, truncated_series_seminorm k F ζ ≠ 0 →
      Real.log (truncated_series_seminorm k (c • F) ζ) = -S + Real.log (truncated_series_seminorm k F ζ) := by
    intro ζ hζ
    rw [hw, Real.log_mul (Real.exp_pos _).ne' hζ, Real.log_exp]
  have hwz : truncated_series_seminorm k F z ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 hz) (Real.rpow_pos_of_pos z.im_pos k).ne'
  have hS' : ∀ ζ ∈ Metric.ball z ρ, truncated_series_seminorm k (c • F) ζ ≤ Real.exp 0 := by
    intro ζ hζ
    rw [hw, Real.exp_zero]
    calc Real.exp (-S) * truncated_series_seminorm k F ζ ≤ Real.exp (-S) * Real.exp S := by
          gcongr
          exact hS ζ hζ
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key := lintegral_series_seminorm_le (hF.const_smul c) hk
    (by simpa [Pi.smul_apply, smul_eq_mul, hc] using hz) hρ le_rfl hS'
  rw [exh_100 z hwz, show (0 : ℝ) - (-S + Real.log (truncated_series_seminorm k F z)) =
    S - Real.log (truncated_series_seminorm k F z) by ring] at key
  refine le_trans (lintegral_mono fun ζ ↦ ?_) key
  rcases eq_or_ne (truncated_series_seminorm k F ζ) 0 with h0 | h0
  · rw [h0, Real.log_zero, sub_zero, ENNReal.ofReal_of_nonpos hS0.le]
    exact zero_le
  · rw [exh_100 ζ h0]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end UpperHalfPlane
