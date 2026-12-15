module

public import P.ComplexKernel_M82095
public import P.NormComplexKernelLe_M47649
public import P.ExistsChartDenominatorOutsidePrime_M30363
public import P.VerticalIntegralShift_M42665
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteGroupAnalysis

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def complex_expansion_term (D : FiniteComplexExpansion sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complex_kernel_3 ξ h s +
    dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem log_add_abs_le_sqrt (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem complex_kernel_norm_le {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖complex_kernel_3 ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have h_ne_zero_782 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have h_le_8697 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := norm_complex_kernel_le hξ hh (s := s) (by linarith)
  have first_period_eq : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have height_bound_prod : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn h_le_8697 (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact height_bound_prod
  have h_loc_14399 : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖complex_kernel_3 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) h_loc_14399 hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem differentiable_on_regularized_kernel_dslope {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have coordinate_height_bound_one : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (complex_kernel_3 ξ h) z := differentiable_at_complex_kernel hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => complex_kernel_3 ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact coordinate_height_bound_one)
  exact (h1.sub h2).differentiableWithinAt

theorem kernel_remainder_decay {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ PrimitiveIdempotentData : ℝ, 0 ≤ PrimitiveIdempotentData ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        PrimitiveIdempotentData / (1 + |s.im|) ^ 2 := by
  have hd := differentiable_on_regularized_kernel_dslope hξ hh
  have h_loc_24899 : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨valuation_intertwining_error_le, h_loc_10337⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono h_loc_24899)
  obtain ⟨PrimeAdicLiftingHypotheses, h_le_1872⟩ : ∃ PrimeAdicLiftingHypotheses : ℝ, PrimeAdicLiftingHypotheses = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have h_le_8382 : 0 ≤ PrimeAdicLiftingHypotheses := by
    rw [h_le_1872]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, mem_base_of_mem_dvr_localizations⟩ : ∃ t1 : ℝ, t1 = ‖complex_kernel_3 ξ h 1‖ := ⟨_, rfl⟩
  have h_loc_3078 : 0 ≤ t1 := by rw [mem_base_of_mem_dvr_localizations]; exact norm_nonneg _
  have h_loc_1679 := abs_nonneg valuation_intertwining_error_le
  refine ⟨9 * |valuation_intertwining_error_le| + 3 / 2 * (PrimeAdicLiftingHypotheses + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := h_loc_10337 s hmem
    have h_le_6657 : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have h_loc_102 : |valuation_intertwining_error_le| ≤ 9 * |valuation_intertwining_error_le| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_le_6657 h_loc_1679]
    calc _ ≤ |valuation_intertwining_error_le| := hb.trans (le_abs_self _)
      _ ≤ 9 * |valuation_intertwining_error_le| / (1 + |s.im|) ^ 2 := h_loc_102
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : complex_kernel_3 ξ h 1 - complex_kernel_3 ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have h_le_8697 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h_le_8697
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖complex_kernel_3 ξ h s‖ ≤ PrimeAdicLiftingHypotheses / (1 + |s.im|) := by
      refine (complex_kernel_norm_le hξ hh h0 h1).trans ?_
      rw [← h_le_1872]
      exact div_le_div_of_nonneg_left h_le_8382 hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖complex_kernel_3 ξ h s - complex_kernel_3 ξ h 1 * (2 / (s + 1))‖ ≤ (PrimeAdicLiftingHypotheses + 4 * t1) / (1 + |s.im|) := by
      calc ‖complex_kernel_3 ξ h s - complex_kernel_3 ξ h 1 * (2 / (s + 1))‖
          ≤ ‖complex_kernel_3 ξ h s‖ + ‖complex_kernel_3 ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ PrimeAdicLiftingHypotheses / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← mem_base_of_mem_dvr_localizations]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 h_loc_3078)
        _ = (PrimeAdicLiftingHypotheses + 4 * t1) / (1 + |s.im|) := by ring
    have eval2_smul_of_is_homogeneous : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have tan_101 : 0 ≤ (PrimeAdicLiftingHypotheses + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖complex_kernel_3 ξ h s - complex_kernel_3 ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((PrimeAdicLiftingHypotheses + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left tan_101 (by positivity) eval2_smul_of_is_homogeneous)
      _ = 3 / 2 * (PrimeAdicLiftingHypotheses + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem differentiable_expansion_integrand (D : FiniteComplexExpansion sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (complex_expansion_term D σ ξ h) z := by
  have h_loc_8439 : 0 < z.re := by linarith
  have h_diff_61 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have eva_108 : D.fn k z ≠ 0 := D.differential_condition_on k z hz
    exact (((D.exists_polynomial_of_growth k).analyticAt z).deriv.differentiableAt).div ((D.exists_polynomial_of_growth k) z) eva_108
  have h_loc_7232 : DifferentiableAt ℂ (complex_kernel_3 ξ h) z := differentiable_at_complex_kernel hξ hh h_loc_8439
  have h_lt_573 := (differentiable_on_regularized_kernel_dslope hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from h_loc_8439))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complex_kernel_3 ξ h s +
    dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem expansion_integrand_strip_bound (D : FiniteComplexExpansion sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖complex_expansion_term D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨intermediate_field_matrix_condition_8, -, intermediate_field_matrix_2⟩ := D.galois_embedding_estimate
  obtain ⟨PrimitiveIdempotentData, h_arg_163, h_loc_6184⟩ := kernel_remainder_decay hξ hh
  obtain ⟨PrimeAdicLiftingHypotheses, h_le_1872⟩ : ∃ PrimeAdicLiftingHypotheses : ℝ, PrimeAdicLiftingHypotheses = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨has_scaled_derivative_denominators, h_loc_4856⟩ : ∃ has_scaled_derivative_denominators : ℝ, has_scaled_derivative_denominators = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have h_le_7157 : 0 ≤ has_scaled_derivative_denominators := by rw [h_loc_4856]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨has_scaled_derivative_denominators * 40 * |intermediate_field_matrix_condition_8| * PrimeAdicLiftingHypotheses + PrimitiveIdempotentData, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have hle_124 : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have exh_100 := log_add_abs_le_sqrt s.im
  have h_diff_61 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |intermediate_field_matrix_condition_8| * √(1 + |s.im|) := by
    intro k
    have hk := intermediate_field_matrix_2 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : intermediate_field_matrix_condition_8 * Real.log (2 + |s.im|) / (1 / 10) = 10 * (intermediate_field_matrix_condition_8 * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self intermediate_field_matrix_condition_8)) hle_124,
      mul_nonneg (abs_nonneg intermediate_field_matrix_condition_8) (sub_nonneg.2 exh_100)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ has_scaled_derivative_denominators * (40 * |intermediate_field_matrix_condition_8| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [h_loc_4856, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h_diff_61 k) (norm_nonneg _)
  have htm : ‖complex_kernel_3 ξ h s‖ ≤ PrimeAdicLiftingHypotheses / (1 + |s.im|) ^ 2 := by
    rw [h_le_1872]
    exact complex_kernel_norm_le hξ hh h0 h1
  have h_le_4369 : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complex_kernel_3 ξ h s‖ ≤
      has_scaled_derivative_denominators * 40 * |intermediate_field_matrix_condition_8| * PrimeAdicLiftingHypotheses * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ has_scaled_derivative_denominators * (40 * |intermediate_field_matrix_condition_8| * √(1 + |s.im|)) * (PrimeAdicLiftingHypotheses / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg h_le_7157 (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have h_le_7972 : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have h_loc_19643 : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have h_le_8181 : PrimitiveIdempotentData / (1 + |s.im|) ^ 2 ≤ PrimitiveIdempotentData * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h_arg_163 h_le_7972) (by positivity)
  calc ‖complex_expansion_term D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complex_kernel_3 ξ h s‖ +
          ‖dslope (fun z => complex_kernel_3 ξ h z - complex_kernel_3 ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ has_scaled_derivative_denominators * 40 * |intermediate_field_matrix_condition_8| * PrimeAdicLiftingHypotheses * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + PrimitiveIdempotentData / (1 + |s.im|) ^ 2 :=
        add_le_add h_le_4369 (hcard.trans (h_loc_6184 s h0 h1))
    _ ≤ (has_scaled_derivative_denominators * 40 * |intermediate_field_matrix_condition_8| * PrimeAdicLiftingHypotheses + PrimitiveIdempotentData) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (has_scaled_derivative_denominators * 40 * |intermediate_field_matrix_condition_8| * PrimeAdicLiftingHypotheses + PrimitiveIdempotentData) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [h_loc_19643]

theorem expansion_integral_shift (D : FiniteComplexExpansion sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => complex_expansion_term D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => complex_expansion_term D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, complex_expansion_term D σ ξ h (2 + t * I) = ∫ t : ℝ, complex_expansion_term D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := expansion_integrand_strip_bound D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (complex_expansion_term D σ ξ h) z :=
    fun z h0 _ => differentiable_expansion_integrand D σ hξ hh (by linarith)
  have h_loc_18012 : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖complex_expansion_term D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have twisted_real_part_cosine_bound : ((x : ℂ) + y * I).re = x := by simp
    have has_fderiv_at_im_of_has_deriv_at : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [twisted_real_part_cosine_bound]; exact hx0) (by rw [twisted_real_part_cosine_bound]; exact hx1)
    rwa [has_fderiv_at_im_of_has_deriv_at] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => complex_expansion_term D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have twisted_real_part_cosine_bound : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [twisted_real_part_cosine_bound]; exact hx0) (by rw [twisted_real_part_cosine_bound]; exact hx1)
    exact ContinuousAt.comp (g := complex_expansion_term D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => complex_expansion_term D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact h_loc_18012 x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := DifferentiableMeasure_1.vertical_integral_shift (f := complex_expansion_term D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => h_loc_18012 x y h0 h1)
  have ite_101 := hint 2 (by norm_num) le_rfl
  have h_loc_8177 := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key ite_101 h_loc_8177
  exact ⟨ite_101, h_loc_8177, key.symm⟩

end ExtendedRiemannHypothesis_1.FiniteGroupAnalysis
