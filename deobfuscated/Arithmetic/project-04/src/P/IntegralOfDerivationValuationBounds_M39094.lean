import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace differential_coordinates

open Hyperbolic_1 Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def det_linear_evaluations_eq_det_mul_det (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def homogeneous_span_bound_of_nullstellensatz (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem complex_smul_eq_re_add_im_1 (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem matrix_kernel_intersection_formula (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [complex_smul_eq_re_add_im_1, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem real_linear_map_imaginary_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, matrix_kernel_intersection_formula, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem coordinate_derivative_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : det_linear_evaluations_eq_det_mul_det L (c • v) = c * det_linear_evaluations_eq_det_mul_det L v := by
  unfold det_linear_evaluations_eq_det_mul_det
  rw [real_linear_map_imaginary_smul, matrix_kernel_intersection_formula]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem parameter_pair_smul_iff (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : homogeneous_span_bound_of_nullstellensatz L (c • v) = conj c * homogeneous_span_bound_of_nullstellensatz L v := by
  unfold homogeneous_span_bound_of_nullstellensatz
  rw [real_linear_map_imaginary_smul, matrix_kernel_intersection_formula]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem coordinate_derivative_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    det_linear_evaluations_eq_det_mul_det L (∑ i ∈ s, w i) = ∑ i ∈ s, det_linear_evaluations_eq_det_mul_det L (w i) := by
  unfold det_linear_evaluations_eq_det_mul_det
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem homogeneous_span_bound_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    homogeneous_span_bound_of_nullstellensatz L (∑ i ∈ s, w i) = ∑ i ∈ s, homogeneous_span_bound_of_nullstellensatz L (w i) := by
  unfold homogeneous_span_bound_of_nullstellensatz
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem fderiv_of_real (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem exists_sum_variables_mul (v : Space_1 n) : v = ∑ j, v j • drop_nonpos_of_zero_direction j := by
  ext k
  simp [drop_nonpos_of_zero_direction, Pi.single_apply]

theorem exists_embedding_tensor_retraction (g : Space_1 n → ℂ) (y v : Space_1 n) :
    exists_real_invertible_intertwiner g y v = ∑ j, v j * exists_real_invertible_intertwiner g y (drop_nonpos_of_zero_direction j) ∧ directional_derivative g y v = exi_114 (prime_factors_at_chart g y) v := by
  constructor
  · show det_linear_evaluations_eq_det_mul_det (fderiv ℝ g y) v = ∑ j, v j * det_linear_evaluations_eq_det_mul_det (fderiv ℝ g y) (drop_nonpos_of_zero_direction j)
    conv_lhs => rw [exists_sum_variables_mul v]
    rw [coordinate_derivative_sum]
    exact Finset.sum_congr rfl fun j _ => coordinate_derivative_smul _ _ _
  · show homogeneous_span_bound_of_nullstellensatz (fderiv ℝ g y) v = ∑ j, homogeneous_span_bound_of_nullstellensatz (fderiv ℝ g y) (drop_nonpos_of_zero_direction j) * conj (v j)
    conv_lhs => rw [exists_sum_variables_mul v]
    rw [homogeneous_span_bound_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [parameter_pair_smul_iff, mul_comm]

theorem star (g : Space_1 n → ℂ) (y v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => conj (g z)) y v = conj (directional_derivative g y v) ∧
      directional_derivative (fun z => conj (g z)) y v = conj (exists_real_invertible_intertwiner g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [exists_real_invertible_intertwiner, directional_derivative, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : Space_1 n → ℂ) (y v : Space_1 n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    exists_real_invertible_intertwiner (fun z => f z + g z) y v = exists_real_invertible_intertwiner f y v + exists_real_invertible_intertwiner g y v ∧
      directional_derivative (fun z => f z + g z) y v = directional_derivative f y v + directional_derivative g y v ∧
      exists_real_invertible_intertwiner (fun z => f z - g z) y v = exists_real_invertible_intertwiner f y v - exists_real_invertible_intertwiner g y v ∧
      directional_derivative (fun z => f z - g z) y v = directional_derivative f y v - directional_derivative g y v ∧
      exists_real_invertible_intertwiner (fun z => f z * g z) y v = f y * exists_real_invertible_intertwiner g y v + exists_real_invertible_intertwiner f y v * g y ∧
      directional_derivative (fun z => f z * g z) y v = f y * directional_derivative g y v + directional_derivative f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [exists_real_invertible_intertwiner, directional_derivative, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem chart_vanishing_iff_complex_linear (g : Space_1 n → ℂ) (y : Space_1 n) :
    prime_factors_at_chart g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : directional_derivative g y v = 0 := by
      rw [(exists_embedding_tensor_retraction g y v).2, h]
      simp [exi_114]
    simp only [directional_derivative] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [prime_factors_at_chart, directional_derivative, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (drop_nonpos_of_zero_direction j) / 2) * I_sq

theorem integral_of_derivation_valuation_bounds (g : Space_1 n → ℂ) (y : Space_1 n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ prime_factors_at_chart g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, chart_vanishing_iff_complex_linear]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have eval2_smul_of_is_homogeneous : ∀ (c : ℂ) (v : Space_1 n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [matrix_kernel_intersection_formula, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : Space_1 n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := eval2_smul_of_is_homogeneous
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem value_direct_sum_ge_log_card (h : ℂ → ℂ) (l : Space_1 n → ℂ) (y v : Space_1 n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    directional_derivative (fun z => h (l z)) y v = directional_derivative h (l y) 1 * conj (fderiv ℂ l y v) := by
  have h_loc_16046 : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh h_loc_16046
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : directional_derivative (fun z => h (l z)) y v = homogeneous_span_bound_of_nullstellensatz (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [directional_derivative, homogeneous_span_bound_of_nullstellensatz, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := parameter_pair_smul_iff (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem logarithmic_size_estimate (χ : ℝ → ℝ) (f : Space_1 n → ℝ) (y v : Space_1 n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    complex_directional_term (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complex_directional_term f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [complex_directional_term, exists_real_invertible_intertwiner, fderiv_of_real, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem norm_complex_directional_term_le (f : Space_1 n → ℝ) (y v : Space_1 n) :
    ‖complex_directional_term f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : complex_directional_term f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [complex_directional_term, exists_real_invertible_intertwiner, fderiv_of_real, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem norm_pairing_sq_le (v a : Space_1 n) : ‖exi_114 v a‖ ^ 2 ≤ exists_bounded_radical_certificate v * exists_bounded_radical_certificate a := by
  unfold exi_114 exists_bounded_radical_certificate
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sq_le_sum_sq (v : Space_1 n) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have hs : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt hs

theorem sum_sq_le_card_mul_norm_sq_1 (v : Space_1 n) : exists_bounded_radical_certificate v ≤ n * ‖v‖ ^ 2 := by
  calc exists_bounded_radical_certificate v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem jacobian_common_zero (g : Space_1 n → ℂ) (y v : Space_1 n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => exists_real_invertible_intertwiner g z v) y ∧ ContDiffAt ℝ ∞ (fun z => directional_derivative g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end differential_coordinates

theorem differential_coordinates : DirectionalDerivativeIdentities where
  coords := fun _ g y v => differential_coordinates.exists_embedding_tensor_retraction g y v
  star := fun _ g y v => differential_coordinates.star g y v
  ring := fun _ f g y v hf hg => differential_coordinates.ring f g y v hf hg
  integral_of_derivation_valuation_bounds := fun _ g y hg => differential_coordinates.integral_of_derivation_valuation_bounds g y hg
  chain := fun _ h l y v hh hl => differential_coordinates.value_direct_sum_ge_log_card h l y v hh hl
  real := fun _ χ f y v hf hχ => differential_coordinates.logarithmic_size_estimate χ f y v hf hχ
  bound := fun _ f y v a => ⟨differential_coordinates.norm_complex_directional_term_le f y v, differential_coordinates.norm_pairing_sq_le v a,
    differential_coordinates.norm_sq_le_sum_sq v, differential_coordinates.sum_sq_le_card_mul_norm_sq_1 v⟩
  smooth := fun _ g y v hg => differential_coordinates.jacobian_common_zero g y v hg

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
