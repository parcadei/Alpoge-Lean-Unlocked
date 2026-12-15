import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Complex Filter Topology

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

private def complex_bilinear_component (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (u w : Space_1 n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem complex_smul_real_decomposition (c : ℂ) (u : Space_1 n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem complex_component_add_left (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (u₁ finite_index_system_data w : Space_1 n) :
    complex_bilinear_component B (u₁ + finite_index_system_data) w = complex_bilinear_component B u₁ w + complex_bilinear_component B finite_index_system_data w := by
  simp only [complex_bilinear_component, smul_add, map_add, add_apply]
  push_cast; ring

private theorem complex_component_add_right (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (u w₁ w₂ : Space_1 n) :
    complex_bilinear_component B u (w₁ + w₂) = complex_bilinear_component B u w₁ + complex_bilinear_component B u w₂ := by
  simp only [complex_bilinear_component, smul_add, map_add]
  push_cast; ring

private theorem complex_component_conj_smul_left (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (c : ℂ) (u w : Space_1 n) :
    complex_bilinear_component B (c • u) w = (starRingEnd ℂ) c * complex_bilinear_component B u w := by
  have h1 := complex_smul_real_decomposition c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complex_bilinear_component, complex_bilinear_component, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem complex_component_smul_right (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (c : ℂ) (u w : Space_1 n) :
    complex_bilinear_component B u (c • w) = c * complex_bilinear_component B u w := by
  have h1 := complex_smul_real_decomposition c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complex_bilinear_component, complex_bilinear_component, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem complex_component_conj_symm (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : Space_1 n) : complex_bilinear_component B w u = (starRingEnd ℂ) (complex_bilinear_component B u w) := by
  simp only [complex_bilinear_component]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem complex_component_eq_matrix_pairing (B : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ) (v : Space_1 n) :
    complex_bilinear_component B v v = star v ⬝ᵥ (Matrix.of fun j k => complex_bilinear_component B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have wed_100 : v = ∑ j, v j • (Pi.single j 1 : Space_1 n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : Space_1 n →+ ℂ := AddMonoidHom.mk' (fun u => complex_bilinear_component B u v) (complex_component_add_left B · · v)
  let R : Space_1 n → Space_1 n →+ ℂ := fun u => AddMonoidHom.mk' (complex_bilinear_component B u) (complex_component_add_right B u)
  have hL : complex_bilinear_component B v v = ∑ j, (starRingEnd ℂ) (v j) * complex_bilinear_component B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [wed_100]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => complex_component_conj_smul_left B _ _ _
  have hR : ∀ j, complex_bilinear_component B (Pi.single j 1) v = ∑ k, v k * complex_bilinear_component B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [wed_100]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => complex_component_smul_right B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem exists_hermitian_matrix_for_levi_form (n : ℕ) (f : Space_1 n → ℝ) (y : Space_1 n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, mem_weight_subgroup_of_block_diagonal f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with h_arg_4920
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => complex_bilinear_component B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [complex_component_conj_symm B hsymm]
    simp
  · rw [← complex_component_eq_matrix_pairing]
    simp [complex_bilinear_component, mem_weight_subgroup_of_block_diagonal, h_arg_4920]

private theorem levi_form_comp_analytic (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    mem_weight_subgroup_of_block_diagonal (f ∘ g) y v = mem_weight_subgroup_of_block_diagonal f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h_loc_2252 : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, h_loc_2252] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold mem_weight_subgroup_of_block_diagonal
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem levi_form_scalar_chain_rule (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    mem_weight_subgroup_of_block_diagonal (χ ∘ f) y v =
      deriv χ (f y) * mem_weight_subgroup_of_block_diagonal f y v + deriv (deriv χ) (f y) * ‖exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have h_diff_37 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h_diff_32 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [h_diff_37, h_diff_32] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_diff_16 : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    h_diff_16.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have h_loc_11417 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖exists_real_invertible_intertwiner (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [exists_real_invertible_intertwiner, h_loc_11417, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, mem_weight_subgroup_of_block_diagonal, mem_weight_subgroup_of_block_diagonal, h2]
  simp
  ring

private def real_bilinear_form (n : ℕ) : Space_1 n →L[ℝ] Space_1 n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (Space_1 n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem differential_norm_sq_formula (n : ℕ) (y v : Space_1 n) :
    real_bilinear_form n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [real_bilinear_form]

private theorem has_fderiv_at_radical_function (n : ℕ) (y : Space_1 n) : HasFDerivAt exists_bounded_radical_certificate (real_bilinear_form n y) y := by
  have h : HasFDerivAt (fun z : Space_1 n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt exists_bounded_radical_certificate _ y from h).congr_fderiv ?_
  ext v
  simp [real_bilinear_form, mul_add]

private theorem complex_derivative_norm_sq (n : ℕ) (y v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal exists_bounded_radical_certificate y v = exists_bounded_radical_certificate v ∧ exists_real_invertible_intertwiner (fun z => (exists_bounded_radical_certificate z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ exists_bounded_radical_certificate = real_bilinear_form n := funext fun z => (has_fderiv_at_radical_function n z).fderiv
  constructor
  · rw [mem_weight_subgroup_of_block_diagonal, hd, ContinuousLinearMap.fderiv, differential_norm_sq_formula, differential_norm_sq_formula, exists_bounded_radical_certificate]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (exists_bounded_radical_certificate z : ℂ)) y = ofRealCLM.comp (real_bilinear_form n y) :=
      (ofRealCLM.hasFDerivAt.comp y (has_fderiv_at_radical_function n y)).fderiv
    rw [exists_real_invertible_intertwiner, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, differential_norm_sq_formula, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem analytic_matrix_property : matrix_analyticity_hypothesis :=
  ⟨exists_hermitian_matrix_for_levi_form, levi_form_comp_analytic, levi_form_scalar_chain_rule, complex_derivative_norm_sq⟩

end w_arith.Hyperbolic_1
