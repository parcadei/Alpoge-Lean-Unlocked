import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.uniform_comparison_condition_1.ComplexFrechetDerivatives

def complex_direction_field (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem complex_direction_field_apply (p q h : ℂ) : complex_direction_field p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [complex_direction_field]

theorem complex_direction_add (p q p' q' : ℂ) : complex_direction_field p q + complex_direction_field p' q' = complex_direction_field (p + p') (q + q') := by
  ext1 h; simp only [add_apply, complex_direction_field_apply]; ring

theorem smul_complex_direction_field (c p q : ℂ) : c • complex_direction_field p q = complex_direction_field (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, complex_direction_field_apply, smul_eq_mul]; ring

theorem intertwiner_at_one {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_direction_field p q) z) : w_arith.Hyperbolic_1.exists_real_invertible_intertwiner f z 1 = p := by
  simp only [w_arith.Hyperbolic_1.exists_real_invertible_intertwiner, h.fderiv, complex_direction_field_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem directional_derivative_one {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_direction_field p q) z) : w_arith.Hyperbolic_1.directional_derivative f z 1 = q := by
  simp only [w_arith.Hyperbolic_1.directional_derivative, h.fderiv, complex_direction_field_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem has_fderiv_at_of_has_deriv_at {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (complex_direction_field d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [complex_direction_field_apply, mul_comm]

theorem has_fderiv_at_conj {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_direction_field p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (complex_direction_field ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [complex_direction_field_apply]; ring

theorem has_fderiv_at_mul {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_direction_field p q) z)
    (hg : HasFDerivAt g (complex_direction_field p' q') z) :
    HasFDerivAt (fun t => f t * g t) (complex_direction_field (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, complex_direction_field_apply, smul_eq_mul]; ring

theorem has_fderiv_at_complex_direction_comp {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (complex_direction_field p q) z) :
    HasFDerivAt (fun t => g (f t)) (complex_direction_field (d * p) (d * q)) z := by
  refine ((has_fderiv_at_of_has_deriv_at hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, complex_direction_field_apply, zero_mul, add_zero]; ring

theorem has_fderiv_at_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (complex_direction_field (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (complex_direction_field (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, complex_direction_field_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem has_fderiv_at_hermitian_pairing {N : ℕ} {U Y : ℂ → Space_1 N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (complex_direction_field (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := has_fderiv_at_sum Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => has_fderiv_at_mul (has_fderiv_at_conj (has_fderiv_at_of_has_deriv_at (hU' i)))
      (has_fderiv_at_of_has_deriv_at (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem direction_eq_conj_of_real {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complex_direction_field p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (complex_direction_field p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [complex_direction_field_apply] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def imaginary_part_matrix : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem imaginary_matrix_eq_twice_re (w h : ℂ) : imaginary_part_matrix w h = 2 * (w * h).re := by
  simp [imaginary_part_matrix]

theorem real_direction_component {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (complex_direction_field (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (complex_direction_field p₁ q₁) z) : w_arith.Hyperbolic_1.mem_weight_subgroup_of_block_diagonal F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => imaginary_part_matrix (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (complex_direction_field (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [complex_direction_field_apply, imaginary_matrix_eq_twice_re]; ring
  have h2 : HasFDerivAt (fun t => imaginary_part_matrix (p t)) (imaginary_part_matrix.comp (complex_direction_field p₁ q₁)) z :=
    imaginary_part_matrix.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [w_arith.Hyperbolic_1.mem_weight_subgroup_of_block_diagonal, h3, ContinuousLinearMap.comp_apply, imaginary_matrix_eq_twice_re, complex_direction_field_apply,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem of_real_eq_sum_enorm_sq {N : ℕ} (v : Space_1 N) : ((w_arith.Hyperbolic_1.exists_bounded_radical_certificate v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [w_arith.Hyperbolic_1.exists_bounded_radical_certificate, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem conj_star_dot_product {N : ℕ} (u w : Space_1 N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem hermitian_metric_gram_formula {N : ℕ} (y V : Space_1 N) : ((w_arith.Hyperbolic_1.measurable_fiber_integral_sum y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [w_arith.Hyperbolic_1.measurable_fiber_integral_sum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    of_real_eq_sum_enorm_sq]
  rw [← Complex.conj_mul', conj_star_dot_product]; ring

theorem has_fderiv_at_direction_sub {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_direction_field p q) z)
    (hg : HasFDerivAt g (complex_direction_field p' q') z) :
    HasFDerivAt (fun t => f t - g t) (complex_direction_field (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, complex_direction_field_apply]; ring

theorem complex_direction_inv {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (complex_direction_field p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (complex_direction_field (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  has_fderiv_at_complex_direction_comp (hasDerivAt_inv h0) hf

def conjugate_dual_list_criterion {N : ℕ} (U Y : ℂ → Space_1 N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem has_deriv_at_pairing {N : ℕ} {U Y : ℂ → Space_1 N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (conjugate_dual_list_criterion U Y) (complex_direction_field (conjugate_dual_list_criterion U (deriv Y) t) (conjugate_dual_list_criterion (deriv U) Y t)) t :=
  has_fderiv_at_hermitian_pairing hU.differentiableAt hY.differentiableAt

theorem radical_bound_pos_of_unit {N : ℕ} {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < w_arith.Hyperbolic_1.exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem conjugate_dual_self_ne_zero {N : ℕ} {X : ℂ → Space_1 N} {t : ℂ} (h : X t ≠ 0) : conjugate_dual_list_criterion X X t ≠ 0 := by
  rw [conjugate_dual_list_criterion, ← of_real_eq_sum_enorm_sq]; exact_mod_cast (radical_bound_pos_of_unit h).ne'

theorem has_fderiv_at_add {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_direction_field p q) z)
    (hg : HasFDerivAt g (complex_direction_field p' q') z) :
    HasFDerivAt (fun t => f t + g t) (complex_direction_field (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact complex_direction_add p q p' q'

theorem has_fderiv_at_const (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (complex_direction_field 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [complex_direction_field_apply]

theorem exists_conjugate_direction {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complex_direction_field p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (complex_direction_field r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← direction_eq_conj_of_real h]; exact h

theorem hyperbolic_bound_nonneg {N : ℕ} (v : Space_1 N) : 0 ≤ w_arith.Hyperbolic_1.exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem hermitian_cauchy_schwarz {N : ℕ} (u w : Space_1 N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ w_arith.Hyperbolic_1.exists_bounded_radical_certificate u * w_arith.Hyperbolic_1.exists_bounded_radical_certificate w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : Space_1 N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = w_arith.Hyperbolic_1.exists_bounded_radical_certificate v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open w_arith.Hyperbolic_1 in
theorem fiber_integral_derivative {N : ℕ} (X V : ℂ → Space_1 N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_loc_24386 : X z ≠ 0) :
    (exists_bounded_radical_certificate (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / exists_bounded_radical_certificate (X z)) • deriv X z) -
      measurable_fiber_integral_sum (X z) (V z) * exists_bounded_radical_certificate (deriv X z)) / exists_bounded_radical_certificate (X z) =
    ‖exists_real_invertible_intertwiner (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1 - deriv a z‖ ^ 2 +
      mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (V t)) z 1 +
      ‖directional_derivative (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 +
      2 * (exists_real_invertible_intertwiner (fun t => (measurable_fiber_integral_sum (X t) (V t) : ℂ)) z 1 * directional_derivative (fun t => (Real.log (exists_bounded_radical_certificate (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (exists_bounded_radical_certificate (X t) : ℂ)) = fun t => conjugate_dual_list_criterion X V t * (conjugate_dual_list_criterion X X t)⁻¹ := by
    funext t; rw [of_real_eq_sum_enorm_sq, div_eq_mul_inv]; rfl
  have h_lt_505 := conjugate_dual_self_ne_zero h_loc_24386
  have hρ := has_deriv_at_pairing hX hX
  have hi := complex_direction_inv hρ h_lt_505
  have h_loc_13041 := has_fderiv_at_mul (has_deriv_at_pairing hX hV) hi
  rw [hP, intertwiner_at_one h_loc_13041, directional_derivative_one h_loc_13041]
  have hL : (fun t => ((Real.log (exists_bounded_radical_certificate (X t)) : ℝ) : ℂ)) = fun t => Complex.log (conjugate_dual_list_criterion X X t) := by
    funext t; rw [Complex.ofReal_log (hyperbolic_bound_nonneg _), of_real_eq_sum_enorm_sq]; rfl
  have h_mem_787 : conjugate_dual_list_criterion X X z ∈ Complex.slitPlane := by
    rw [conjugate_dual_list_criterion, ← of_real_eq_sum_enorm_sq]; exact Complex.ofReal_mem_slitPlane.2 (radical_bound_pos_of_unit h_loc_24386)
  have h_loc_13903 := has_fderiv_at_complex_direction_comp (Complex.hasDerivAt_log h_mem_787) hρ
  rw [hL, directional_derivative_one h_loc_13903]
  set graded_generator_bound : ℂ → ℂ := fun t => ((conjugate_dual_list_criterion X (deriv X) t * conjugate_dual_list_criterion V V t + conjugate_dual_list_criterion X X t * conjugate_dual_list_criterion V (deriv V) t -
      conjugate_dual_list_criterion X (deriv V) t * conjugate_dual_list_criterion V X t - conjugate_dual_list_criterion X V t * conjugate_dual_list_criterion V (deriv X) t) * conjugate_dual_list_criterion X X t -
      2 * (conjugate_dual_list_criterion X X t * conjugate_dual_list_criterion V V t - conjugate_dual_list_criterion X V t * conjugate_dual_list_criterion V X t) * conjugate_dual_list_criterion X (deriv X) t) *
      ((conjugate_dual_list_criterion X X t)⁻¹ * (conjugate_dual_list_criterion X X t)⁻¹ * (conjugate_dual_list_criterion X X t)⁻¹) with h_loc_17082
  have h_monic_44 : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (measurable_fiber_integral_sum (X s) (V s) : ℂ))
      (complex_direction_field (graded_generator_bound t) ((starRingEnd ℂ) (graded_generator_bound t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne h_loc_24386] with t h_loc_4551 h_ne_131 h_arg_12425
    have h_loc_1093 := conjugate_dual_self_ne_zero h_arg_12425
    have h_loc_15463 := has_deriv_at_pairing h_loc_4551 h_loc_4551
    have exists_strip_exp_power := complex_direction_inv h_loc_15463 h_loc_1093
    have h := has_fderiv_at_mul (has_fderiv_at_direction_sub (has_fderiv_at_mul h_loc_15463 (has_deriv_at_pairing h_ne_131 h_ne_131))
      (has_fderiv_at_mul (has_deriv_at_pairing h_loc_4551 h_ne_131) (has_deriv_at_pairing h_ne_131 h_loc_4551))) (has_fderiv_at_mul exists_strip_exp_power exists_strip_exp_power)
    have h_loc_24996 : (fun s => (measurable_fiber_integral_sum (X s) (V s) : ℂ)) = fun s => (conjugate_dual_list_criterion X X s * conjugate_dual_list_criterion V V s -
        conjugate_dual_list_criterion X V s * conjugate_dual_list_criterion V X s) * ((conjugate_dual_list_criterion X X s)⁻¹ * (conjugate_dual_list_criterion X X s)⁻¹) := by
      funext s; rw [hermitian_metric_gram_formula, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← h_loc_24996] at h
    refine exists_conjugate_direction h ?_
    simp only [h_loc_17082]
    field_simp
    ring
  have h_loc_23188 : HasFDerivAt graded_generator_bound _ z :=
    has_fderiv_at_mul (has_fderiv_at_direction_sub (has_fderiv_at_mul (has_fderiv_at_direction_sub (has_fderiv_at_direction_sub (has_fderiv_at_add
      (has_fderiv_at_mul (has_deriv_at_pairing hX hX.deriv) (has_deriv_at_pairing hV hV))
      (has_fderiv_at_mul hρ (has_deriv_at_pairing hV hV.deriv)))
      (has_fderiv_at_mul (has_deriv_at_pairing hX hV.deriv) (has_deriv_at_pairing hV hX)))
      (has_fderiv_at_mul (has_deriv_at_pairing hX hV) (has_deriv_at_pairing hV hX.deriv))) hρ)
      (has_fderiv_at_mul (has_fderiv_at_mul (has_fderiv_at_const 2 z) (has_fderiv_at_direction_sub
        (has_fderiv_at_mul hρ (has_deriv_at_pairing hV hV))
        (has_fderiv_at_mul (has_deriv_at_pairing hX hV) (has_deriv_at_pairing hV hX))))
        (has_deriv_at_pairing hX hX.deriv)))
      (has_fderiv_at_mul (has_fderiv_at_mul hi hi) hi)
  rw [real_direction_component h_monic_44 h_loc_23188, intertwiner_at_one h_monic_44.self_of_nhds]
  have h_loc_7390 : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply h_loc_7390
  push_cast [of_real_eq_sum_enorm_sq, hermitian_metric_gram_formula]
  simp only [h_loc_17082, conjugate_dual_list_criterion, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, conj_star_dot_product,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := h_lt_505
  field_simp
  ring

open w_arith.Hyperbolic_1 in
theorem fiber_integral_product_identity {N : ℕ} (X V : ℂ → Space_1 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_loc_24386 : X z ≠ 0) :
    ‖directional_derivative (fun t => star (X t) ⬝ᵥ V t / exists_bounded_radical_certificate (X t)) z 1‖ ^ 2 ≤ measurable_fiber_integral_sum (X z) (deriv X z) * measurable_fiber_integral_sum (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (exists_bounded_radical_certificate (X t) : ℂ)) = fun t => conjugate_dual_list_criterion X V t * (conjugate_dual_list_criterion X X t)⁻¹ := by
    funext t; rw [of_real_eq_sum_enorm_sq, div_eq_mul_inv]; rfl
  have h_lt_505 := conjugate_dual_self_ne_zero h_loc_24386
  have h_loc_13041 := has_fderiv_at_mul (has_deriv_at_pairing hX hV) (complex_direction_inv (has_deriv_at_pairing hX hX) h_lt_505)
  rw [hP, directional_derivative_one h_loc_13041]
  have hr : 0 < exists_bounded_radical_certificate (X z) := radical_bound_pos_of_unit h_loc_24386
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := h_lt_505
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := conjugate_dual_list_criterion (deriv X) V z * (conjugate_dual_list_criterion X X z)⁻¹ +
    conjugate_dual_list_criterion X V z * (-(conjugate_dual_list_criterion X X z ^ 2)⁻¹ * conjugate_dual_list_criterion (deriv X) X z) with hq
  have c1 : q * (exists_bounded_radical_certificate (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, conjugate_dual_list_criterion, of_real_eq_sum_enorm_sq, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_product, Complex.star_def]
    field_simp
    ring
  have c2 : ((measurable_fiber_integral_sum (X z) (deriv X z) * exists_bounded_radical_certificate (X z) : ℝ) : ℂ) = ((exists_bounded_radical_certificate u : ℝ) : ℂ) := by
    push_cast [of_real_eq_sum_enorm_sq, hermitian_metric_gram_formula]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_product, Complex.star_def]
    field_simp
    ring
  have curve_point_vanishing_of_fiber_hypotheses : ((measurable_fiber_integral_sum (X z) (V z) * exists_bounded_radical_certificate (X z) : ℝ) : ℂ) = ((exists_bounded_radical_certificate w : ℝ) : ℂ) := by
    push_cast [of_real_eq_sum_enorm_sq, hermitian_metric_gram_formula]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, conj_star_dot_product, Complex.star_def]
    field_simp
    ring
  have shifted_commutator_sandwich_eq_zero : ‖q‖ * exists_bounded_radical_certificate (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have mul_106 : measurable_fiber_integral_sum (X z) (deriv X z) * exists_bounded_radical_certificate (X z) = exists_bounded_radical_certificate u := by exact_mod_cast c2
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : measurable_fiber_integral_sum (X z) (V z) * exists_bounded_radical_certificate (X z) = exists_bounded_radical_certificate w := by exact_mod_cast curve_point_vanishing_of_fiber_hypotheses
  have cs := hermitian_cauchy_schwarz u w
  rw [← shifted_commutator_sandwich_eq_zero, ← mul_106, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at cs
  have h5 : ‖q‖ ^ 2 * exists_bounded_radical_certificate (X z) ^ 2 ≤ (measurable_fiber_integral_sum (X z) (deriv X z) * measurable_fiber_integral_sum (X z) (V z)) * exists_bounded_radical_certificate (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end w_arith.Hyperbolic_1.uniform_comparison_condition_1.ComplexFrechetDerivatives
