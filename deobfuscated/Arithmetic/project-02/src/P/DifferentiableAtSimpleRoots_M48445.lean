import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.DifferentiableMap_3

private lemma eval_monic_polynomial {d : ℕ} (b : Fin d → ℂ) (z : ℂ) :
    (monic_of_monic_specializations b).eval z = z ^ d + ∑ j, b j * z ^ (j : ℕ) := by
  simp [monic_of_monic_specializations, eval_finsetSum]

private lemma has_deriv_at_div_of_zero {q r : ℂ → ℂ} {w₀ q' : ℂ} (hq : HasDerivAt q q' w₀)
    (tan_101 : q w₀ = 0) (hr : ContinuousAt r w₀) (hr0 : r w₀ ≠ 0) :
    HasDerivAt (fun w => q w / r w) (q' / r w₀) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hq ⊢
  have h_le_7000 : slope (fun w => q w / r w) w₀ = fun w => slope q w₀ w / r w := by
    funext w
    simp only [slope_def_field, tan_101, zero_div, sub_zero]
    ring
  rw [h_le_7000]
  exact hq.div (hr.tendsto.mono_left nhdsWithin_le_nhds) hr0

theorem differentiable_at_simple_roots {d : ℕ} {c F : ℂ → Fin d → ℂ} {w₀ : ℂ}
    (hc : DifferentiableAt ℂ c w₀) (hF : ContinuousAt F w₀)
    (hFc : ∀ᶠ w in 𝓝 w₀, monic_of_monic_specializations (c w) = ∏ i, (X - C (F w i)))
    (hinj : Function.Injective (F w₀)) : DifferentiableAt ℂ F w₀ := by
  rw [differentiableAt_pi]
  intro i
  set z₀ := F w₀ i with hz₀
  have hcj : ∀ j, DifferentiableAt ℂ (fun w => c w j) w₀ := differentiableAt_pi.1 hc
  have h_le_4490 : ∀ j, ContinuousAt (fun w => F w j) w₀ := fun j =>
    (continuous_apply j).continuousAt.comp hF
  set q : ℂ → ℂ := fun w => (monic_of_monic_specializations (c w)).eval z₀ with h_arg_1052
  set r : ℂ → ℂ := fun w => ∏ j ∈ Finset.univ.erase i, (z₀ - F w j) with h_arg_5195
  have hq : DifferentiableAt ℂ q w₀ := by
    simp only [h_arg_1052, eval_monic_polynomial]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun j _ => (hcj j).mul_const _)
  have hfac : ∀ᶠ w in 𝓝 w₀, q w = (z₀ - F w i) * r w := by
    filter_upwards [hFc] with w hw
    simp only [h_arg_1052, h_arg_5195, hw, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase _ (fun j => z₀ - F w j) (Finset.mem_univ i)).symm
  have hr : ContinuousAt r w₀ := by
    simp only [h_arg_5195]
    exact tendsto_finsetProd _ fun j _ => (continuousAt_const.sub (h_le_4490 j) : ContinuousAt _ w₀)
  have hr0 : r w₀ ≠ 0 := by
    simp only [h_arg_5195]
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
    exact (Finset.ne_of_mem_erase hj) (hinj h).symm
  have tan_101 : q w₀ = 0 := by
    have := hfac.self_of_nhds
    rw [this, hz₀, sub_self, zero_mul]
  have h_loc_10698 : ∀ᶠ w in 𝓝 w₀, r w ≠ 0 := hr.eventually_ne hr0
  have heq : (fun w => F w i) =ᶠ[𝓝 w₀] fun w => z₀ - q w / r w := by
    filter_upwards [hfac, h_loc_10698] with w hw hw'
    rw [hw, mul_div_cancel_right₀ _ hw']
    ring
  rw [heq.differentiableAt_iff]
  exact (differentiableAt_const _).sub
    (has_deriv_at_div_of_zero hq.hasDerivAt tan_101 hr hr0).differentiableAt

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.DifferentiableMap_3
