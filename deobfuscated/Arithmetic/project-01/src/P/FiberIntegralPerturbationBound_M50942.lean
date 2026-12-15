import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.CircleIntegrals

open w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (V : Space_1 N) : exists_bounded_radical_certificate (c • V) = ‖c‖ ^ 2 * exists_bounded_radical_certificate V := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma radical_parallelogram (W V : Space_1 N) : exists_bounded_radical_certificate (W + V) + exists_bounded_radical_certificate (W - V) = 2 * exists_bounded_radical_certificate W + 2 * exists_bounded_radical_certificate V := by
  simp only [exists_bounded_radical_certificate, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma complex_norm_sq_parallelogram (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem fiber_integral_smul (y V : Space_1 N) (c : ℂ) : measurable_fiber_integral_sum y (c • V) = ‖c‖ ^ 2 * measurable_fiber_integral_sum y V := by
  simp only [measurable_fiber_integral_sum, quadratic_value_smul_eq_sq_mul, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma fiber_integral_parallelogram (y W V : Space_1 N) :
    measurable_fiber_integral_sum y (W + V) + measurable_fiber_integral_sum y (W - V) = 2 * measurable_fiber_integral_sum y W + 2 * measurable_fiber_integral_sum y V := by
  have hn := radical_parallelogram W V
  have hd := complex_norm_sq_parallelogram (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [measurable_fiber_integral_sum, div_eq_mul_inv]
  linear_combination (exists_bounded_radical_certificate y * (exists_bounded_radical_certificate y ^ 2)⁻¹) * hn - (exists_bounded_radical_certificate y ^ 2)⁻¹ * hd

private lemma continuous_fiber_integral (y : Space_1 N) : Continuous fun V : Space_1 N => measurable_fiber_integral_sum y V := by
  unfold measurable_fiber_integral_sum exists_bounded_radical_certificate
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma circle_average_neg (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem fiber_integral_quadratic_expansion (y W U : Space_1 N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => measurable_fiber_integral_sum y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => measurable_fiber_integral_sum y (W + t • U)) 0 s = measurable_fiber_integral_sum y W + s ^ 2 * measurable_fiber_integral_sum y U := by
  set f : ℂ → ℝ := fun t => measurable_fiber_integral_sum y (W + t • U) with hf
  have hcont : Continuous f := (continuous_fiber_integral y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * measurable_fiber_integral_sum y W + 2 * s ^ 2 * measurable_fiber_integral_sum y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have polynomial_criterion_of_level_bounds : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = measurable_fiber_integral_sum y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [fiber_integral_parallelogram, fiber_integral_smul, polynomial_criterion_of_level_bounds, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    circle_average_neg f s] at hsum
  linarith

theorem fiber_integral_perturbation_bound {y W U : Space_1 N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (h_loc_4271 : ∀ t ∈ sphere (0 : ℂ) |s|, measurable_fiber_integral_sum y (W + t • U) - c t - ε * e t ≤ G + θ)
    (h_le_993 : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (h_arg_3189 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    measurable_fiber_integral_sum y W + s ^ 2 * measurable_fiber_integral_sum y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, h_loc_3284⟩ := fiber_integral_quadratic_expansion y W U s
  have h_integrable_29 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => measurable_fiber_integral_sum y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => measurable_fiber_integral_sum y (W + t • U) - c t - ε * e t) 0 s := hfc.sub h_integrable_29
  have hle := Real.circleAverage_mono_on_of_le_circle hg h_loc_4271
  rw [Real.circleAverage_fun_sub hfc h_integrable_29, Real.circleAverage_fun_sub hf hc, h_loc_3284] at hle
  have eval2_smul_of_is_homogeneous : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [eval2_smul_of_is_homogeneous] at hle
  have := mul_le_mul_of_nonneg_left h_arg_3189 hε
  linarith

end w_arith.Hyperbolic_1.CircleIntegrals
