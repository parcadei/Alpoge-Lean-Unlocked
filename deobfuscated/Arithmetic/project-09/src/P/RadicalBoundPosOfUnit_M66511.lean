import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.MinimumPrincipleClosedBall_M03153

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticDirectionalDerivative

private lemma quadratic_value_smul_eq_sq_mul {N : ℕ} (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma real_analytic_norm_sq {N : ℕ} {φ : ℂ → Space_1 N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => exists_bounded_radical_certificate (φ y)) x := by
  unfold exists_bounded_radical_certificate
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have twisted_real_part_cosine_bound : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have has_fderiv_at_im_of_has_deriv_at : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (twisted_real_part_cosine_bound.mul twisted_real_part_cosine_bound).add (has_fderiv_at_im_of_has_deriv_at.mul has_fderiv_at_im_of_has_deriv_at)

private lemma cont_diff_radical_certificate {N : ℕ} : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma radical_bound_pos_of_unit {N : ℕ} {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact wed_100 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold exists_bounded_radical_certificate
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma weight_subgroup_sub {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : mem_weight_subgroup_of_block_diagonal (f₁ - f₂) z v = mem_weight_subgroup_of_block_diagonal f₁ z v - mem_weight_subgroup_of_block_diagonal f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [mem_weight_subgroup_of_block_diagonal, this]
  simp
  ring

private lemma quadratic_form_derivative (hL : matrix_analyticity_hypothesis) (c d : ℝ) (z : ℂ) :
    mem_weight_subgroup_of_block_diagonal ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have eval2_smul_of_is_homogeneous : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 eval2_smul_of_is_homogeneous hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (exists_bounded_radical_certificate : Space_1 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [exists_bounded_radical_certificate]
  have hl : mem_weight_subgroup_of_block_diagonal (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (Space_1 1) exists_bounded_radical_certificate _ z 1 (cont_diff_radical_certificate.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [exists_bounded_radical_certificate]
  rw [hd, hl]
  simp

theorem analytic_ball_estimate (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (h_loc_3728 : analytic_derivative_condition_14) {N : ℕ}
    {S : Set (Space_1 N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → Space_1 N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h_le_396 : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (h_loc_17407 : ∀ z ∈ ball (0 : ℂ) R, measurable_fiber_integral_sum (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ exists_bounded_radical_certificate (exp (h z) • g z) ∧ exists_bounded_radical_certificate (exp (h z) • g z) ≤ N := by
  have nonvanishing_on_closed_ball_of_frequently : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ h_le_396 z hz)
  have h_lt_593 : ∀ z ∈ ball (0 : ℂ) R, 0 < exists_bounded_radical_certificate (g z) := fun z hz => radical_bound_pos_of_unit (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (exists_bounded_radical_certificate (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with h_arg_849
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (exists_bounded_radical_certificate (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (h_lt_593 _ (hmem ζ hζ))).comp
        (f := fun ζ => exists_bounded_radical_certificate (g ((r : ℂ) * ζ))) (real_analytic_norm_sq h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := h_loc_3728 f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have twisted_real_part_cosine_bound : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (exists_bounded_radical_certificate (g z)) := by
    intro z hz
    have coordinate_height_bound_one : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ coordinate_height_bound_one)
    have h_ne_zero_640 : (r : ℂ) * (z / r) = z := by field_simp
    simp only [h_arg_849, h_ne_zero_640, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → Space_1 N := fun z => exp (h z) • g z with h_arg_8043
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (nonvanishing_on_closed_ball_of_frequently hz))
  have h_loc_19712 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have h_diff_11 : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (h_loc_19712 z (ball_subset_closedBall hz)).differentiableWithinAt
  have h_loc_8338 : ∀ z, exists_bounded_radical_certificate (G z) = Real.exp (2 * (h z).re) * exists_bounded_radical_certificate (g z) := by
    intro z
    rw [h_arg_8043, quadratic_value_smul_eq_sq_mul, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have h_lt_1250 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < exists_bounded_radical_certificate (G z) := fun z hz => by
    rw [h_loc_8338]; exact mul_pos (Real.exp_pos _) (h_lt_593 z (nonvanishing_on_closed_ball_of_frequently hz))
  have h_loc_20819 : ∀ z ∈ sphere (0 : ℂ) r, exists_bounded_radical_certificate (G z) = 1 := by
    intro z hz
    have hp := h_lt_593 z (nonvanishing_on_closed_ball_of_frequently (sphere_subset_closedBall hz))
    rw [h_loc_8338, twisted_real_part_cosine_bound z hz, show 2 * (-(1 / 2) * Real.log (exists_bounded_radical_certificate (g z))) = -Real.log (exists_bounded_radical_certificate (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have h_loc_18213 : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (h_loc_19712 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ exists_bounded_radical_certificate (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [h_loc_20819 w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (exists_bounded_radical_certificate (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with h_arg_13349
  have h_loc_2874 : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have h_loc_15793 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (exists_bounded_radical_certificate (G z))) z := by
    intro z hz
    have hco_100 : ContDiffAt ℝ 2 G z :=
      ((h_diff_11.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (cont_diff_radical_certificate.contDiffAt.comp z hco_100).log (h_lt_1250 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (h_loc_15793 z hz).sub (h_loc_2874 z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, mem_weight_subgroup_of_block_diagonal v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_loc_18931 : G z ≠ 0 := fun h0 => by simpa [h0, exists_bounded_radical_certificate] using h_lt_1250 z hz'
    rw [h_arg_13349, weight_subgroup_sub (h_loc_15793 z hz) (h_loc_2874 z), quadratic_form_derivative hL]
    have nor_101 : ContDiffAt ℝ 2 (fun w : Space_1 N => Real.log (exists_bounded_radical_certificate w)) (G z) :=
      cont_diff_radical_certificate.contDiffAt.log (h_lt_1250 z hz').ne'
    have h_mem_309 : AnalyticAt ℂ G z := h_diff_11.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (Space_1 N) (fun w : Space_1 N => Real.log (exists_bounded_radical_certificate w)) G z 1 nor_101 h_mem_309
    have e2 := (((hG N 0).2 (G z) h_loc_18931).2 (fderiv ℂ G z 1)).1
    have has_deriv_at_radial_eval : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have spe_100 : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      has_deriv_at_radial_eval.deriv
    have finite_prime_condition_of_max_valuation_diff := (((hG N 0).2 (g z) (hg0 z (nonvanishing_on_closed_ball_of_frequently hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have integral_polynomial_hypothesis_of_aux_conditions : mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate (G z))) z 1 = measurable_fiber_integral_sum (g z) (deriv g z) := by
      change mem_weight_subgroup_of_block_diagonal ((fun w : Space_1 N => Real.log (exists_bounded_radical_certificate w)) ∘ G) z 1 = _
      rw [e1, e2, spe_100]; exact finite_prime_condition_of_max_valuation_diff
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    linarith [h_loc_17407 z (nonvanishing_on_closed_ball_of_frequently hz')]
  have noe_100 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [h_arg_13349, h_loc_20819 z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have hco_100 : ContinuousOn G (closedBall 0 r) := fun z hz => (h_loc_19712 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((cont_diff_radical_certificate.continuous.comp_continuousOn hco_100)).log (fun z hz => (h_lt_1250 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have stable_subspace_of_commuting_span := DirectionalHessian.minimum_principle_closed_ball hvc hcont hneg noe_100
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := stable_subspace_of_commuting_span z hz'
    simp only [h_arg_13349, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (exists_bounded_radical_certificate (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (exists_bounded_radical_certificate (G z))) := Real.exp_le_exp.2 hle
      _ = exists_bounded_radical_certificate (G z) := Real.exp_log (h_lt_1250 z hz')
  · change exists_bounded_radical_certificate (G z) ≤ N
    unfold exists_bounded_radical_certificate
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (h_loc_18213 i z hz)
      _ = N := by simp

end w_arith.Hyperbolic_1.AnalyticDirectionalDerivative
