module

public import P.IntegrableComplexKernel_M63315

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem abs_le_of_lipschitz_on (hG : LipschitzOnWith L G (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  have h := hG.dist_le_mul t ht 0 (Set.mem_Ici.2 le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht] at h
  have := abs_sub_abs_le_abs_sub (G t) (G 0)
  linarith

theorem integrable_laplace_kernel_1 (hG : LipschitzOnWith L G (Set.Ici 0)) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => (|G 0| + L * t) * Real.exp (-s.re * t)) (Set.Ioi 0) := by
    have h1 := exp_neg_integrableOn_Ioi 0 hs
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hs
    simp only [Real.rpow_one] at h2
    have h3 : IntegrableOn (fun t : ℝ => |G 0| * Real.exp (-s.re * t) +
        (L : ℝ) * (t * Real.exp (-s.re * t))) (Set.Ioi 0) :=
      (h1.const_mul |G 0|).add (h2.const_mul (L : ℝ))
    exact h3.congr_fun (fun t _ => by ring) measurableSet_Ioi
  refine hb.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hG.continuousOn.mono Set.Ioi_subset_Ici_self)).mul (by fun_prop)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have twisted_real_part_cosine_bound : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [twisted_real_part_cosine_bound]
    exact mul_le_mul_of_nonneg_right (abs_le_of_lipschitz_on hG (le_of_lt ht)) (Real.exp_pos _).le

noncomputable def complex_kernel_2 (G : ℝ → ℝ) (σ : ℝ) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ioi 0) (fun t : ℝ => (G t : ℂ) * Complex.exp (-(σ : ℂ) * t)) t

theorem integrable_damped_transform (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (complex_kernel_2 G σ) := by
  unfold complex_kernel_2
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrable_laplace_kernel_1 hG (s := (σ : ℂ)) (by simpa using hσ)

theorem laplace_convolution_eq (hG : LipschitzOnWith L G (Set.Ici 0))
    (h_loc_23120 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ u : ℝ, complex_kernel_2 G σ (T - u) * complex_kernel_1 u =
      ∫ ξ : ℝ, complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := integrable_damped_transform hG hσ
  simp_rw [fourier_test_integral, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1
    funext ξ
    have h1 : (fun u : ℝ => complex_kernel_2 G σ (T - u) *
        (Complex.exp (2 * π * (u * ξ) * Complex.I) * complex_test_function ξ)) =
        fun u => (fun t : ℝ => complex_kernel_2 G σ t *
          (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complex_test_function ξ)) (T - u) := by
      funext u
      simp
    rw [h1]
    refine (integral_sub_left_eq_self (fun t : ℝ => complex_kernel_2 G σ t *
      (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complex_test_function ξ)) volume T).trans ?_
    have h2 : ∀ t : ℝ, complex_kernel_2 G σ t *
        (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complex_test_function ξ) =
        Set.indicator (Set.Ioi 0) (fun t : ℝ =>
          (complex_test_function ξ * Complex.exp (2 * π * (T * ξ) * Complex.I)) *
            ((G t : ℂ) * Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t))) t := by
      intro t
      simp only [complex_kernel_2, Set.indicator]
      split_ifs
      · have he : Complex.exp (-(σ : ℂ) * t) * Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) =
            Complex.exp (2 * π * (T * ξ) * Complex.I) *
              Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        linear_combination ((G t : ℂ) * complex_test_function ξ) * he
      · simp
    simp_rw [h2]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, ← h_loc_23120 _ (by simp [hσ])]
  · have hb : Integrable (fun z : ℝ × ℝ => ‖complex_kernel_2 G σ (T - z.1)‖ * ‖complex_test_function z.2‖)
        (volume.prod volume) :=
      (hg.comp_sub_left T).norm.mul_prod schwartz_test_function_1.integrable.norm
    refine hb.mono' ?_ ?_
    · have hc : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (2 * π * ((z.1 : ℂ) * z.2) * Complex.I) * complex_test_function z.2) :=
        (Complex.continuous_exp.comp ((continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)).mul
          (continuous_complex_test_function.comp continuous_snd)
      exact (hg.comp_sub_left T).aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, norm_mul, Complex.norm_exp]
      simp

end com_125
