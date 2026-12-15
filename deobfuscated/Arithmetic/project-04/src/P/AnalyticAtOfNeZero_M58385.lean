import P.HyperbolicBoundNonneg_M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace AnalyticMeasure_1

def finite_complex_sum_1 (T : Finset ℂ) (N : ℕ) (s : ℂ) : ℂ := (∏ t ∈ T, (s - t)) / s ^ (N + T.card + 1)

variable {T : Finset ℂ} {w : ℂ → ℝ} {N : ℕ} {C : ℝ}

theorem analytic_at_of_ne_zero {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ (finite_complex_sum_1 T N) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => ∏ t ∈ T, (z - t)) s :=
    Finset.analyticAt_fun_prod T fun t _ => analyticAt_id.sub analyticAt_const
  exact h.div (analyticAt_id.pow _) (pow_ne_zero _ hs)

private theorem vanishing_factor_eq_zero_of_mem {s : ℂ} (hs : s ∈ T) : finite_complex_sum_1 T N s = 0 := by
  rw [finite_complex_sum_1, Finset.prod_eq_zero hs (sub_self s), zero_div]

private theorem norm_weighted_factor_le (hb : ∀ s ∉ T, |w s| ≤ C * (1 + ‖s‖ ^ 2) ^ N) (z : ℂ) :
    ‖w z * ‖finite_complex_sum_1 T N z‖ ^ 2‖ ≤ |C| * (1 + ‖z‖ ^ 2) ^ N * ‖finite_complex_sum_1 T N z‖ ^ 2 := by
  by_cases hz : z ∈ T
  · simp [vanishing_factor_eq_zero_of_mem hz]
  · rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
    gcongr
    exact (hb z hz).trans (by gcongr; exact le_abs_self C)

theorem continuous_on_weighted_product (hc : ∀ s ∉ T, ContinuousAt w s) (hb : ∀ s ∉ T, |w s| ≤ C * (1 + ‖s‖ ^ 2) ^ N) :
    ContinuousOn (fun s => w s * ‖finite_complex_sum_1 T N s‖ ^ 2) {s | 1 ≤ ‖s‖} := by
  intro s hs
  have hs0 : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hs)
  have hd : ContinuousAt (fun z => ‖finite_complex_sum_1 T N z‖ ^ 2) s := (analytic_at_of_ne_zero hs0).continuousAt.norm.pow 2
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hT : s ∈ T
  · have hg : ContinuousAt (fun z : ℂ => |C| * (1 + ‖z‖ ^ 2) ^ N * ‖finite_complex_sum_1 T N z‖ ^ 2) s :=
      ContinuousAt.mul (by fun_prop) hd
    rw [ContinuousAt] at hg ⊢
    simp only [vanishing_factor_eq_zero_of_mem hT, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hg ⊢
    exact squeeze_zero_norm (norm_weighted_factor_le hb) hg
  · exact (hc s hT).mul hd

private theorem norm_interpolation_kernel_le {z : ℂ} (hz : ∀ t ∈ T, ‖t‖ ≤ ‖z‖) :
    ‖finite_complex_sum_1 T N z‖ ≤ (2 * ‖z‖) ^ T.card / ‖z‖ ^ (N + T.card + 1) := by
  rw [finite_complex_sum_1, norm_div, norm_pow, norm_prod, ← Finset.prod_const]
  gcongr with t ht
  linarith [norm_sub_le z t, hz t ht]

theorem tendsto_weighted_product_zero (hb : ∀ s ∉ T, |w s| ≤ C * (1 + ‖s‖ ^ 2) ^ N) :
    Tendsto (fun s => w s * ‖finite_complex_sum_1 T N s‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hlim : Tendsto (fun z : ℂ => |C| * 2 ^ N * 4 ^ T.card * ‖z‖⁻¹ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (hn.inv_tendsto_atTop.pow 2).const_mul (|C| * 2 ^ N * 4 ^ T.card)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hn.eventually_ge_atTop 1, hn.eventually_ge_atTop (∑ t ∈ T, ‖t‖)] with z h1 hz
  have h0 : ‖z‖ ≠ 0 := (one_pos.trans_le h1).ne'
  have hd := norm_interpolation_kernel_le (N := N) fun t ht =>
    (Finset.single_le_sum (fun t _ => norm_nonneg t) ht).trans hz
  calc ‖w z * ‖finite_complex_sum_1 T N z‖ ^ 2‖ ≤ |C| * (1 + ‖z‖ ^ 2) ^ N * ‖finite_complex_sum_1 T N z‖ ^ 2 := norm_weighted_factor_le hb z
    _ ≤ |C| * (2 * ‖z‖ ^ 2) ^ N * ((2 * ‖z‖) ^ T.card / ‖z‖ ^ (N + T.card + 1)) ^ 2 := by
      gcongr
      nlinarith
    _ = |C| * 2 ^ N * 4 ^ T.card * ‖z‖⁻¹ ^ 2 := by
      rw [show (4 : ℝ) ^ T.card = 2 ^ (T.card * 2) by rw [mul_comm, pow_mul]; norm_num]
      field_simp
      ring

end AnalyticMeasure_1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
