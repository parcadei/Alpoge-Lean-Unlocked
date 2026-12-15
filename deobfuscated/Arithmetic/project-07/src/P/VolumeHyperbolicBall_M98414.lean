module
public import P.LintegralBallEqDiskIntegral_M23317
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory

private lemma has_deriv_at_hyperbolic_density {x : ℝ} (hx : x ^ 2 ≠ 1) :
    HasDerivAt (fun r : ℝ ↦ 2 / (1 - r ^ 2)) (x * (4 / (1 - x ^ 2) ^ 2)) x := by
  have hx' : 1 - x ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h := (((hasDerivAt_pow 2 x).const_sub 1).inv hx').const_mul 2
  convert h using 1
  · funext r
    simp [div_eq_mul_inv]
  · field_simp
    ring

theorem volume_hyperbolic_ball (z : ℍ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (Metric.ball z ρ) = ENNReal.ofReal (4 * Real.pi * Real.sinh (ρ / 2) ^ 2) := by
  rw [← setLIntegral_one, lintegral_ball_eq_disk_integral z ρ (fun _ ↦ 1)]
  simp only [mul_one]
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm]
  set tendsto_inv_pow_at_top_zero := Real.tanh (ρ / 2) with hr0
  have hc : 0 < Real.cosh (ρ / 2) := Real.cosh_pos _
  have h_lt_949 : 0 < tendsto_inv_pow_at_top_zero := by
    rw [hr0, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) hc
  have h_lt_758 : tendsto_inv_pow_at_top_zero < 1 := Real.tanh_lt_one _
  set g : ℝ → ℝ := fun r ↦ r * (4 / (1 - r ^ 2) ^ 2) with hg
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) tendsto_inv_pow_at_top_zero).indicator
        (fun w ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) (Complex.polarCoord.symm p) =
      (Set.Iio tendsto_inv_pow_at_top_zero).indicator (fun r ↦ ENNReal.ofReal (g r)) p.1
          * (fun _ : ℝ ↦ (1 : ENNReal)) p.2 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 < tendsto_inv_pow_at_top_zero
    · have hm : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) tendsto_inv_pow_at_top_zero := by
        rw [mem_ball_zero_iff, hn]; exact h
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_Iio.2 h), hn, smul_eq_mul, mul_one,
        hg, ← ENNReal.ofReal_mul hp1.le]
    · have hm : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) tendsto_inv_pow_at_top_zero := by
        rw [mem_ball_zero_iff, hn]; exact h
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h' ↦ h (Set.mem_Iio.1 h'))]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul
      ((Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Iio).aemeasurable
      aemeasurable_const,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hI : Set.Iio tendsto_inv_pow_at_top_zero ∩ Set.Ioi 0 = Set.Ioo 0 tendsto_inv_pow_at_top_zero := by
    ext x; simp [and_comm]
  have hcont : ContinuousOn g (Set.Icc 0 tendsto_inv_pow_at_top_zero) := by
    refine continuousOn_id.mul (continuousOn_const.div (by fun_prop) fun x hx ↦ ?_)
    have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    exact pow_ne_zero _ (by linarith)
  have hint : IntegrableOn g (Set.Ioo 0 tendsto_inv_pow_at_top_zero) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 tendsto_inv_pow_at_top_zero)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ mul_nonneg hx.1.le (by positivity)
  have hderiv : ∀ x ∈ Set.uIcc 0 tendsto_inv_pow_at_top_zero,
      HasDerivAt (fun r : ℝ ↦ 2 / (1 - r ^ 2)) (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le h_lt_949.le] at hx
    have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    exact has_deriv_at_hyperbolic_density this.ne
  rw [hI, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h_lt_949.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc h_lt_949.le)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
  rw [← ENNReal.ofReal_mul' (by linarith [Real.pi_pos])]
  congr 1
  have hcs := Real.cosh_sq_sub_sinh_sq (ρ / 2)
  rw [hr0, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [hcs]
  linear_combination 4 * hcs

end UpperHalfPlane
