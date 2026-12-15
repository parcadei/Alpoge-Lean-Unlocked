import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticDerivatives_4

open w_arith.Hyperbolic_1

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma directional_derivative_one (f : ℂ → ℂ) (z : ℂ) : directional_derivative f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [directional_derivative]

private lemma intertwiner_at_one (f : ℂ → ℂ) (z : ℂ) : exists_real_invertible_intertwiner f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [exists_real_invertible_intertwiner]

private lemma directional_derivative_eq_fderiv {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : directional_derivative f z 1 = (L 1 + I * L I) / 2 := by
  rw [directional_derivative_one, h.fderiv]

private lemma wirtinger_deriv_eq_fderiv {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : exists_real_invertible_intertwiner f z 1 = (L 1 - I * L I) / 2 := by
  rw [intertwiner_at_one, h.fderiv]

private lemma directional_derivative_mul_2 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional_derivative (fun t => f t * g t) z 1 = directional_derivative f z 1 * g z + f z * directional_derivative g z 1 := by
  rw [directional_derivative_eq_fderiv (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), directional_derivative_one, directional_derivative_one]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma directional_derivative_sub_1 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional_derivative (fun t => f t - g t) z 1 = directional_derivative f z 1 - directional_derivative g z 1 := by
  rw [directional_derivative_eq_fderiv (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), directional_derivative_one, directional_derivative_one]
  simp only [sub_apply]
  ring

private lemma wirtinger_deriv_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    exists_real_invertible_intertwiner (fun t => f t - g t) z 1 = exists_real_invertible_intertwiner f z 1 - exists_real_invertible_intertwiner g z 1 := by
  rw [wirtinger_deriv_eq_fderiv (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), intertwiner_at_one, intertwiner_at_one]
  simp only [sub_apply]
  ring

private lemma directional_derivative_star (f : ℂ → ℂ) (z : ℂ) : directional_derivative (fun t => star (f t)) z 1 = star (exists_real_invertible_intertwiner f z 1) := by
  simp only [directional_derivative_one, intertwiner_at_one, fderiv_star]
  simp

private lemma derivative_conjugate_eq_conjugate (f : ℂ → ℂ) (z : ℂ) : exists_real_invertible_intertwiner (fun t => star (f t)) z 1 = star (directional_derivative f z 1) := by
  simp only [directional_derivative_one, intertwiner_at_one, fderiv_star]
  simp
  ring

private lemma real_fderiv_eq_mul_deriv (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma imaginary_unit_mul_twice (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma directional_derivative_eq_zero_3 (h : DifferentiableAt ℂ f z) : directional_derivative f z 1 = 0 := by
  rw [directional_derivative_one, real_fderiv_eq_mul_deriv h, real_fderiv_eq_mul_deriv h, imaginary_unit_mul_twice]
  ring

private lemma differential_one_eq_deriv (h : DifferentiableAt ℂ f z) : exists_real_invertible_intertwiner f z 1 = deriv f z := by
  rw [intertwiner_at_one, real_fderiv_eq_mul_deriv h, real_fderiv_eq_mul_deriv h, imaginary_unit_mul_twice]
  ring

private lemma cont_diff_at_directional_deriv (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => directional_derivative f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [directional_derivative]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma cont_diff_at_complex_derivative (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => exists_real_invertible_intertwiner f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [exists_real_invertible_intertwiner]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma continuous_at_directional_derivative (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => directional_derivative f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [directional_derivative]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma continuous_at_wirtinger_deriv (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => exists_real_invertible_intertwiner f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [exists_real_invertible_intertwiner]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma cont_diff_at_star {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma directional_derivatives_commute_1 (h : ContDiffAt ℝ 2 f z) :
    directional_derivative (fun t => exists_real_invertible_intertwiner f t 1) z 1 = exists_real_invertible_intertwiner (fun t => directional_derivative f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => exists_real_invertible_intertwiner f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [intertwiner_at_one]; ring
  have e2 : (fun t => directional_derivative f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [directional_derivative_one]; ring
  rw [e1, e2, directional_derivative_eq_fderiv (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    wirtinger_deriv_eq_fderiv (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma circle_average_zero_of_vanishes {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrable_on_unit_ball_1 {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma norm_sq_le_completed_square (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem analytic_boundary_decomposition (hG : analytic_differential_hypothesis_1) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (h_loc_22438 : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖directional_derivative P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, h_loc_19712⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      exists_real_invertible_intertwiner w t 1 * star (w t) - w t * star (directional_derivative w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have polynomial_differentiation : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have exists_norm_reduction : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (polynomial_differentiation z hz)).sub (cont_diff_at_star (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have has_deriv_at_linear_mul_difference : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have continuous_matrix_eq : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := cont_diff_at_complex_derivative (exists_norm_reduction z hz)
    have h2 := cont_diff_at_directional_deriv (exists_norm_reduction z hz)
    have h3 : ContDiffAt ℝ 1 w z := (exists_norm_reduction z hz).of_le (by norm_num)
    rw [h_loc_19712]
    exact ((h1.mul (cont_diff_at_star h3)).sub (h3.mul (cont_diff_at_star h2))).sub (h3.mul (has_deriv_at_linear_mul_difference z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2 ≤ ‖directional_derivative P z 1‖ ^ 2 + (directional_derivative G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have bounded_bilinear_relation_complexity : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have adjoin_bound_of_polynomial_relation : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have pulled_back_operator_condition : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have h_diff_12 : DifferentiableAt ℝ a z := adjoin_bound_of_polynomial_relation.restrictScalars ℝ
    have h_diff_73 : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (cont_diff_at_star (hb2 z hz)).differentiableAt (by norm_num)
    have iterated_directional_deriv : DifferentiableAt ℝ w z := (exists_norm_reduction z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => exists_real_invertible_intertwiner w t 1) z :=
      (cont_diff_at_complex_derivative (exists_norm_reduction z hz)).differentiableAt (by norm_num)
    have h_diff_25 : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (cont_diff_at_star (exists_norm_reduction z hz)).differentiableAt (by norm_num)
    have h_diff_71 : DifferentiableAt ℝ (fun t => star (directional_derivative w t 1)) z :=
      (cont_diff_at_star (cont_diff_at_directional_deriv (exists_norm_reduction z hz))).differentiableAt (by norm_num)
    have h_diff_9 : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have h_diff_38 : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := h_diff_9.restrictScalars ℝ
    have h_loc_18369 : exists_real_invertible_intertwiner w z 1 = exists_real_invertible_intertwiner P z 1 - deriv a z := by
      rw [hw, wirtinger_deriv_sub (f := fun t => P t - a t) (g := fun t => star (b t)) (bounded_bilinear_relation_complexity.sub h_diff_12) h_diff_73,
        wirtinger_deriv_sub bounded_bilinear_relation_complexity h_diff_12, differential_one_eq_deriv adjoin_bound_of_polynomial_relation, derivative_conjugate_eq_conjugate, directional_derivative_eq_zero_3 pulled_back_operator_condition, star_zero, sub_zero]
    have h_loc_13289 : directional_derivative w z 1 = directional_derivative P z 1 - star (deriv b z) := by
      rw [hw, directional_derivative_sub_1 (f := fun t => P t - a t) (g := fun t => star (b t)) (bounded_bilinear_relation_complexity.sub h_diff_12) h_diff_73,
        directional_derivative_sub_1 bounded_bilinear_relation_complexity h_diff_12, directional_derivative_eq_zero_3 adjoin_bound_of_polynomial_relation, directional_derivative_star, differential_one_eq_deriv pulled_back_operator_condition, sub_zero]
    have h_le_3399 : directional_derivative G z 1 = (directional_derivative (fun t => exists_real_invertible_intertwiner w t 1) z 1 * star (w z) + exists_real_invertible_intertwiner w z 1 * star (exists_real_invertible_intertwiner w z 1)) -
        (directional_derivative w z 1 * star (directional_derivative w z 1) + w z * star (exists_real_invertible_intertwiner (fun t => directional_derivative w t 1) z 1)) -
        directional_derivative w z 1 * (2 * deriv b z) := by
      rw [h_loc_19712, directional_derivative_sub_1 (f := fun t => exists_real_invertible_intertwiner w t 1 * star (w t) - w t * star (directional_derivative w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul h_diff_25).sub (iterated_directional_deriv.mul h_diff_71)) (iterated_directional_deriv.mul h_diff_38),
        directional_derivative_sub_1 (f := fun t => exists_real_invertible_intertwiner w t 1 * star (w t)) (g := fun t => w t * star (directional_derivative w t 1))
          (D1.mul h_diff_25) (iterated_directional_deriv.mul h_diff_71),
        directional_derivative_mul_2 D1 h_diff_25, directional_derivative_mul_2 iterated_directional_deriv h_diff_71, directional_derivative_mul_2 iterated_directional_deriv h_diff_38, directional_derivative_star, directional_derivative_star, directional_derivative_eq_zero_3 h_diff_9]
      ring
    rw [directional_derivatives_commute_1 (exists_norm_reduction z hz)] at h_le_3399
    have hP' : directional_derivative P z 1 = directional_derivative w z 1 + star (deriv b z) := by rw [h_loc_13289]; ring
    rw [h_le_3399, ← h_loc_18369, hP']
    exact norm_sq_le_completed_square _ _ _ _ _
  have h_loc_23872 : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [h_loc_22438 z hz]
  have h_loc_3284 : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    circle_average_zero_of_vanishes fun z hz => by rw [h_loc_19712]; simp [h_loc_23872 z hz]
  have ist_101 : IntegrableOn (fun z => ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrable_on_unit_ball_1 fun z hz =>
    ((continuous_at_wirtinger_deriv ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have ite_101 : IntegrableOn (fun z => ‖directional_derivative P z 1‖ ^ 2) (ball 0 1) := integrable_on_unit_ball_1 fun z hz =>
    (continuous_at_directional_derivative ((hP z hz).of_le (by norm_num))).norm.pow 2
  have ite_102 : IntegrableOn (fun z => directional_derivative G z 1) (ball 0 1) := integrable_on_unit_ball_1 fun z hz =>
    continuous_at_directional_derivative (continuous_matrix_eq z hz)
  have fou_104 : IntegrableOn (fun z => (directional_derivative G z 1).re) (ball 0 1) := integrable_on_unit_ball_1 fun z hz =>
    Complex.continuous_re.continuousAt.comp (continuous_at_directional_derivative (continuous_matrix_eq z hz))
  have twisted_real_part_cosine_bound := integral_re (𝕜 := ℂ) ite_102
  simp only [RCLike.re_to_complex] at twisted_real_part_cosine_bound
  calc ∫ z in ball (0 : ℂ) 1, ‖exists_real_invertible_intertwiner P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖directional_derivative P z 1‖ ^ 2 + (directional_derivative G z 1).re) :=
        setIntegral_mono_on ist_101 (ite_101.add fou_104) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖directional_derivative P z 1‖ ^ 2 := by
        rw [integral_add ite_101 fou_104, twisted_real_part_cosine_bound, hG.2 G continuous_matrix_eq, h_loc_3284]
        simp

end w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticDerivatives_4
