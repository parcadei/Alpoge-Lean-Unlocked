module

public import P.NormKroneckerEqMul_M44995
public import P.PowMulMemOfSpanMulLe_M01774

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
open galois_weight_type
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem one_lt_exponent_1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem integral_kernel_zero (μ : ℝ) : integral_kernel_3 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem integral_kernel_equals_rounded_power (ht : 0 < t) (μ : ℝ) : integral_kernel_3 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem integral_kernel_bounds_2 (ht : 0 < t) (hμ : 0 < μ) : t ≤ integral_kernel_3 p t μ ∧ integral_kernel_3 p t μ < p * t :=
  integral_kernel_equals_rounded_power (p := p) ht μ ▸ LogarithmicBounds.pow_mul_mem_of_span_mul_le one_lt_exponent_1 ht hμ
theorem integral_kernel_eq_power (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    integral_kernel_3 p t μ = μ * (p : ℝ) ^ n := by
  rw [integral_kernel_equals_rounded_power ht, LogarithmicBounds.plane_interpolation_bound one_lt_exponent_1 hμ (LogarithmicBounds.pow_mul_mem_of_span_mul_le one_lt_exponent_1 ht hμ) ⟨h₁, h₂⟩]
theorem integral_kernel_eq_self (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : integral_kernel_3 p t μ = μ := by
  simpa using integral_kernel_eq_power (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem integral_kernel_mul_period (hμ : 0 < μ) (ht : 0 ≤ t) : integral_kernel_3 p t (p * μ) = integral_kernel_3 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [integral_kernel_zero, integral_kernel_zero]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_exponent_1
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := LogarithmicBounds.pow_mul_mem_of_span_mul_le (one_lt_exponent_1 (p := p)) ht hμ
  rw [integral_kernel_equals_rounded_power ht μ, ← e]
  exact integral_kernel_eq_power ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem kernel_eventually_constant (ht : 0 < t) (hμ : 0 < μ) (h : integral_kernel_3 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, integral_kernel_3 p s μ = integral_kernel_3 p t μ := by
  have hw := integral_kernel_bounds_2 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, integral_kernel_3 p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [integral_kernel_equals_rounded_power ht] at h₁ h₂ ⊢
  exact integral_kernel_eq_power hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_integral_kernel {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => integral_kernel_3 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def weighted_order_difference (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - integral_kernel_3 p t μ|
omit [Fact p.Prime] in
theorem weighted_order_difference_nonneg : 0 ≤ weighted_order_difference p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem weighted_order_difference_sq : weighted_order_difference p t μ ^ 2 = ((p + 1) * t / 2 - integral_kernel_3 p t μ) ^ 2 := sq_abs _
theorem weighted_order_difference_le (ht : 0 ≤ t) (hμ : 0 < μ) : weighted_order_difference p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [weighted_order_difference, integral_kernel_zero]
  have hw := integral_kernel_bounds_2 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem weighted_order_difference_le_1 (ht : 0 ≤ t) (hμ : 0 < μ) : weighted_order_difference p t μ ≤ (p + 1) / 2 * t :=
  (weighted_order_difference_le ht hμ).trans (by linarith)
theorem weighted_order_difference_le_abs (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : weighted_order_difference p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((weighted_order_difference_le_1 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := weighted_order_difference_le (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [weighted_order_difference, integral_kernel_eq_power ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem weighted_order_le_add_dist (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    weighted_order_difference p t μ ≤ weighted_order_difference p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [weighted_order_difference_le_1 (p := p) ht hμ, weighted_order_difference_nonneg (p := p) (t := 0) (μ := μ)]
  refine (weighted_order_difference_le_abs ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← integral_kernel_equals_rounded_power hs, weighted_order_difference, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem abs_weighted_order_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |weighted_order_difference p t μ - weighted_order_difference p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := weighted_order_le_add_dist (p := p) hs ht hμ
  have h₂ := weighted_order_le_add_dist (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem weighted_order_sq_sub_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |weighted_order_difference p t μ ^ 2 - weighted_order_difference p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : weighted_order_difference p t μ + weighted_order_difference p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [weighted_order_difference_le_1 (p := p) ht hμ, weighted_order_difference_le_1 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg weighted_order_difference_nonneg weighted_order_difference_nonneg)]
  refine (mul_le_mul h (abs_weighted_order_sub_le hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem weighted_order_difference_normalize (hμ : 0 < μ) : weighted_order_difference p t μ = μ * weighted_order_difference p (t / μ) 1 := by
  have h : integral_kernel_3 p t μ = μ * integral_kernel_3 p (t / μ) 1 := by
    simp only [integral_kernel_3, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [weighted_order_difference, weighted_order_difference, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuous_on_weighted_order_difference (ht : 0 ≤ t) : ContinuousOn (weighted_order_difference p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => weighted_order_difference p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using abs_weighted_order_sub_le (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => weighted_order_difference_normalize hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem galois_weight_estimate (γ : galois_weight_type (p := p)) : γ.galois_weight_expression m = ∫ μ, 2 * weighted_order_difference p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [galois_weight_expression, weighted_order_difference_sq]
include h
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_interval {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem galois_weight_property (γ : galois_weight_type (p := p)) : Integrable (fun μ => 2 * weighted_order_difference p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable_of_bounded_on_interval h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_integral_kernel hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ weighted_order_difference_nonneg ((weighted_order_difference_le_1 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
