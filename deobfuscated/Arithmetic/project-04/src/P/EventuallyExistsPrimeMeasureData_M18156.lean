import P.HyperbolicBoundNonneg_M71967

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.SmoothCutoff

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.ContinuousDerivatives
  w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.AnalyticDerivative_1

variable {n : ℕ}

def graded_piece_1 (y : Space_1 n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - exists_bounded_radical_certificate y))

theorem graded_piece_smooth : ContDiff ℝ ∞ (graded_piece_1 : Space_1 n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub cont_diff_radical_certificate))

theorem cutoff_eq_one_of_dist_le {y : Space_1 n} (hy : exists_bounded_radical_certificate y < 1 / 16) : graded_piece_1 y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero_of_dist_ge {y : Space_1 n} (hy : 1 / 4 ≤ exists_bounded_radical_certificate y) : graded_piece_1 y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem truncated_polynomial_degree (y : Space_1 n) : 0 ≤ graded_piece_1 y ∧ graded_piece_1 y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_derivative_zero_near_origin {y : Space_1 n} (hy : exists_bounded_radical_certificate y < 1 / 16) : fderiv ℝ graded_piece_1 y = 0 := by
  have h : (graded_piece_1 : Space_1 n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : Space_1 n | exists_bounded_radical_certificate z < 1 / 16} :=
      isOpen_lt (cont_diff_radical_certificate (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using cutoff_eq_one_of_dist_le hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem exists_uniform_cutoff_derivative_bound : ∃ K, 0 ≤ K ∧ ∀ y : Space_1 n, ‖fderiv ℝ graded_piece_1 y‖ ≤ K := by
  have hsupp : HasCompactSupport (graded_piece_1 : Space_1 n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space_1 n) 1) fun y hy => cutoff_eq_zero_of_dist_ge ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [norm_sq_le_coordinate_bound y]
  obtain ⟨K, hK⟩ := (graded_piece_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def eventually_exists_prime_measure_data (P : Space_1 n → ℂ) (y : Space_1 n) : ℂ := (graded_piece_1 y : ℂ) * cexp (1 / 2 * P y)

theorem cutoff_eventually_zero (P : Space_1 n → ℂ) {y : Space_1 n} (hy : 1 / 4 < exists_bounded_radical_certificate y) :
    eventually_exists_prime_measure_data P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : Space_1 n | 1 / 4 < exists_bounded_radical_certificate z} := isOpen_lt continuous_const (cont_diff_radical_certificate (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [eventually_exists_prime_measure_data, cutoff_eq_zero_of_dist_ge hz.le]

theorem sublevel_mem_unit_ball {y : Space_1 n} (hy : exists_bounded_radical_certificate y < 1) : y ∈ ball (0 : Space_1 n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [norm_sq_le_coordinate_bound y, norm_nonneg y]

theorem smooth_cutoff_extension {P : Space_1 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (eventually_exists_prime_measure_data P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : exists_bounded_radical_certificate y < 1
  · have h_loc_15097 : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (sublevel_mem_unit_ball hy))
    exact (ofRealCLM.contDiff.comp graded_piece_smooth).contDiffAt.mul
      ((contDiffAt_const.mul h_loc_15097).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (cutoff_eventually_zero P (by linarith))

theorem norm_direction_le_one (j : Fin n) : ‖drop_nonpos_of_zero_direction j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [drop_nonpos_of_zero_direction]
  · simp [drop_nonpos_of_zero_direction, h]

theorem norm_cexp_half_sq (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem cutoff_product_derivative_bound {P : Space_1 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : Space_1 n}
    (hy : y ∈ ball (0 : Space_1 n) 1) (u : Space_1 n) :
    ‖directional_derivative (eventually_exists_prime_measure_data P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖directional_derivative P y u‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖ * ‖u‖) := by
  have h_loc_13041 : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (graded_piece_1 z : ℂ)) (ofRealCLM.comp (fderiv ℝ graded_piece_1 y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((graded_piece_smooth.differentiable (by simp)) y).hasFDerivAt
  have hE := (h_loc_13041.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (graded_piece_1 z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ graded_piece_1 y
  have key : directional_derivative (eventually_exists_prime_measure_data P) y u = cexp (1 / 2 * P y) * ((graded_piece_1 y : ℂ) / 2 * directional_derivative P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold directional_derivative
    rw [show eventually_exists_prime_measure_data P = fun z => (graded_piece_1 z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(graded_piece_1 y : ℂ) / 2 * directional_derivative P y u‖ ≤ ‖directional_derivative P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (truncated_polynomial_degree y).1]
    have := (truncated_polynomial_degree y).2
    have := norm_nonneg (directional_derivative P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem cutoff_error_of_derivative_bound {P : Space_1 n → ℂ} {v : Space_1 n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (graded_piece_1 : Space_1 n → ℝ) y‖ ≤ K)
    (h_mem_1051 : ∀ y ∈ ball (0 : Space_1 n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖directional_derivative P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖directional_derivative (eventually_exists_prime_measure_data P) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (-v y) ≤ radial_profile (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖eventually_exists_prime_measure_data P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ exists_bounded_radical_certificate y → eventually_exists_prime_measure_data P y = 0) ∧
    ‖eventually_exists_prime_measure_data P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : Space_1 n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [norm_cexp_half_sq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h_mem_1051 y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : Space_1 n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [eventually_exists_prime_measure_data, cutoff_eq_zero_of_dist_ge hy], ?_⟩
  · by_cases h1 : exists_bounded_radical_certificate y < 1
    · have hy := sublevel_mem_unit_ball h1
      have hd := cutoff_product_derivative_bound hP hy (drop_nonpos_of_zero_direction j)
      have hdP := (h_mem_1051 y hy).2 (drop_nonpos_of_zero_direction j)
      have hax := norm_direction_le_one j
      have hny := norm_nonneg y
      have h_le_2821 : ‖directional_derivative P y (drop_nonpos_of_zero_direction j)‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖ * ‖drop_nonpos_of_zero_direction j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖ := by
        have := norm_nonneg (fderiv ℝ (graded_piece_1 : Space_1 n → ℝ) y)
        have : c * ‖y‖ * ‖drop_nonpos_of_zero_direction j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (drop_nonpos_of_zero_direction j)]
      have hsq : ‖directional_derivative (eventually_exists_prime_measure_data P) y (drop_nonpos_of_zero_direction j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left h_le_2821 (norm_nonneg _))) 2
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have h_loc_3471 : ‖directional_derivative (eventually_exists_prime_measure_data P) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖) ^ 2 := by
        calc ‖directional_derivative (eventually_exists_prime_measure_data P) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans parabolic_lie_automorphism_exp_of_nilpotent_ad) (sq_nonneg _)
      by_cases h2 : exists_bounded_radical_certificate y < 1 / 16
      · simp only [radial_profile, h2, ↓reduceIte]
        rw [cutoff_derivative_zero_near_origin h2, norm_zero, add_zero] at h_loc_3471
        refine h_loc_3471.trans ?_
        have hn := norm_sq_le_coordinate_bound y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * exists_bounded_radical_certificate y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * exists_bounded_radical_certificate y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * exists_bounded_radical_certificate y := by ring
      · simp only [radial_profile, h2, h1, ↓reduceIte]
        refine h_loc_3471.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ graded_piece_1 y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ exists_bounded_radical_certificate y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (eventually_exists_prime_measure_data P) y = 0 := by
        rw [(cutoff_eventually_zero P (by linarith : (1 : ℝ) / 4 < exists_bounded_radical_certificate y)).fderiv_eq, fderiv_const_apply]
      simp only [radial_profile, h1, h2, ↓reduceIte, directional_derivative, hz]
      simp
  · by_cases h1 : exists_bounded_radical_certificate y < 1
    · have hy := sublevel_mem_unit_ball h1
      have : ‖eventually_exists_prime_measure_data P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [eventually_exists_prime_measure_data, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (truncated_polynomial_degree y).1]
        have := (truncated_polynomial_degree y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖eventually_exists_prime_measure_data P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show eventually_exists_prime_measure_data P y = 0 by simp [eventually_exists_prime_measure_data, cutoff_eq_zero_of_dist_ge (by linarith : (1 : ℝ) / 4 ≤ exists_bounded_radical_certificate y)]]
      simp [Real.exp_nonneg]
  · have h0 : exists_bounded_radical_certificate (0 : Space_1 n) = 0 := by simp [exists_bounded_radical_certificate]
    have hc0 := cutoff_eq_one_of_dist_le (n := n) (y :=           0) (by rw [h0]; norm_num)
    have twisted_real_part_cosine_bound : (P 0).re = v 0 := by
      have := (h_mem_1051 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [eventually_exists_prime_measure_data, hc0, Complex.ofReal_one, one_mul, norm_cexp_half_sq, twisted_real_part_cosine_bound, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.SmoothCutoff
