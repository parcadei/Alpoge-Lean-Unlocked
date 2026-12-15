import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticExtension_2

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma star_dot_self_eq_1 (y : Space_1 N) : star y ⬝ᵥ y = (exists_bounded_radical_certificate y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, exists_bounded_radical_certificate, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_coord_sq_le_energy (u : Space_1 N) : ‖u‖ ^ 2 ≤ exists_bounded_radical_certificate u := by
  have h : ‖u‖ ≤ Real.sqrt (exists_bounded_radical_certificate u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate u) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate u := Real.sq_sqrt (hyperbolic_bound_nonneg u)

private lemma abs_second_variation_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |mem_weight_subgroup_of_block_diagonal f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold mem_weight_subgroup_of_block_diagonal
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma directional_form_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

private lemma cont_diff_at_of_ne_zero {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma second_variation_add_radial (hL : matrix_analyticity_hypothesis) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ≠ 0)
    (V : Space_1 N) (a : ℂ) : mem_weight_subgroup_of_block_diagonal φ y (V + a • y) = mem_weight_subgroup_of_block_diagonal φ y V := by
  let g : ℂ × Space_1 N → Space_1 N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (Space_1 N) +
      (ContinuousLinearMap.fst ℂ ℂ (Space_1 N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × Space_1 N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × Space_1 N) (Space_1 N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact cont_diff_at_of_ne_zero hφ hy) hga
  have h2 := hL.2.1 (ℂ × Space_1 N) (Space_1 N) φ Prod.snd ((0 : ℂ), y) (a, V) (cont_diff_at_of_ne_zero hφ hy)
    analyticAt_snd
  rw [directional_form_congr heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma second_variation_smul (hL : matrix_analyticity_hypothesis) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space_1 N) : mem_weight_subgroup_of_block_diagonal φ (c • y) (c • V) = mem_weight_subgroup_of_block_diagonal φ y V := by
  have hcomp : φ ∘ (fun z : Space_1 N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : Space_1 N => c • z) (c • ContinuousLinearMap.id ℂ (Space_1 N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (Space_1 N) (Space_1 N) φ (fun z => c • z) y V
    (cont_diff_at_of_ne_zero hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma hermitian_potential_add_radial {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : Space_1 N}
    (h_loc_24416 : M.mulVec y = 0) (V : Space_1 N) (a : ℂ) : exists_hermitian_quadratic_potential M (V + a • y) = exists_hermitian_quadratic_potential M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star h_loc_24416
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold exists_hermitian_quadratic_potential
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, h_loc_24416, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma hermitian_potential_smul_2 (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : Space_1 N) :
    exists_hermitian_quadratic_potential M (c • V) = ‖c‖ ^ 2 * exists_hermitian_quadratic_potential M V := by
  unfold exists_hermitian_quadratic_potential
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma hermitian_potential_smul_1 (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : Space_1 N) :
    exists_hermitian_quadratic_potential (r • M) V = r * exists_hermitian_quadratic_potential M V := by
  unfold exists_hermitian_quadratic_potential
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma hermitian_potential_smul (C : ConeMatrixWitness N n) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) {c : ℂ} (hc : c ≠ 0)
    (V : Space_1 N) : exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span (c • y))) (c • V) = exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V := by
  rw [hermitian_potential_smul_2, (C.left_integral_valuation_presentation.2.1 y hy).2.2 c hc]
  change _ = exists_hermitian_quadratic_potential ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.pow_dvd_of_mem_sup_span (c • y))) V
  rw [hermitian_potential_smul_1]

private lemma quadratic_coeff_abs_le (M : Matrix (Fin N) (Fin N) ℂ) (u : Space_1 N) :
    |exists_hermitian_quadratic_potential M u| ≤ (∑ i, ∑ j, ‖M i j‖) * exists_bounded_radical_certificate u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |exists_hermitian_quadratic_potential M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_coord_sq_le_energy u) hs

theorem gram_form_change_of_basis (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (V : Space_1 N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.gram_form_eq_quadratic_of_sum δ φ (c • y) (c • V + a • y) = C.gram_form_eq_quadratic_of_sum δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have polynomial_degree_condition_holds_11 : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.left_integral_valuation_presentation.2.1 y hy
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  rw [(((h_loc_12706 N 0).2 y hy0).2 V).2.2.2 c a hc, polynomial_degree_condition_holds_11, hermitian_potential_smul C hy hc, hermitian_potential_add_radial hK.1.1 hK.2.1,
    second_variation_smul hL hφ hy0 hc, second_variation_add_radial hL hφ hy0]

private lemma exists_unit_level_representative (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (h_loc_18719 : analytic_section_differentiability_condition) (C : ConeMatrixWitness N n)
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (V : Space_1 N) :
    ∃ y₀ ∈ {x ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate x = 1}, ∃ u : Space_1 N, exists_bounded_radical_certificate u = measurable_fiber_integral_sum y V ∧ φ y = φ y₀ ∧
      exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V = exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y₀)) u ∧ mem_weight_subgroup_of_block_diagonal φ y V = mem_weight_subgroup_of_block_diagonal φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := radical_bound_pos_of_unit hy0
  obtain ⟨r, h_loc_24420, rea_104⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = exists_bounded_radical_certificate y :=
    ⟨Real.sqrt (exists_bounded_radical_certificate y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h_loc_24420.ne'
  have h_loc_19846 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with h_arg_13498
  have h_loc_7969 : y = (r : ℂ) • y₀ := by rw [h_arg_13498, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (exists_bounded_radical_certificate y : ℂ)
  set W := V - t • y with h_loc_14994
  have hW : star y ⬝ᵥ W = 0 := by
    rw [h_loc_14994, dotProduct_sub, dotProduct_smul, star_dot_self_eq_1, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [h_loc_14994, sub_add_cancel]
  have h_loc_17407 : measurable_fiber_integral_sum y V = exists_bounded_radical_certificate W / exists_bounded_radical_certificate y := by
    have h := (((h_loc_12706 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold measurable_fiber_integral_sum; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.homogeneous_system_of_integral_extension := (((h_loc_18719 N n C.toPair.toCone).2.2 y hy).1 _ h_loc_19846).1
  have hK := C.left_integral_valuation_presentation.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h_loc_24420.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y h_loc_19846).symm, ?_, ?_⟩
  · rw [h_arg_13498, quadratic_value_smul_eq_sq_mul, hnr, rea_104, inv_mul_cancel₀ hpos.ne']
  · rw [quadratic_value_smul_eq_sq_mul, hnr, rea_104, h_loc_17407, div_eq_inv_mul]
  · rw [hVW, hermitian_potential_add_radial hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, h_loc_7969]
    exact hermitian_potential_smul C hy₀ hrc _
  · rw [hVW, second_variation_add_radial hL hφ hy0 W t]
    conv_lhs => rw [hWr, h_loc_7969]
    exact second_variation_smul hL hφ hy₀.1 hrc _

theorem exists_lipschitz_remainder (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (h_loc_18719 : analytic_section_differentiability_condition) (C : ConeMatrixWitness N n)
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) : ∃ b, ∀ y ∈ C.homogeneous_system_of_integral_extension, |φ y| ≤ b ∧ ∀ V,
      |exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V| ≤ b * measurable_fiber_integral_sum y V ∧ |mem_weight_subgroup_of_block_diagonal φ y V| ≤ b * measurable_fiber_integral_sum y V := by
  set S := {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1}
  have hS : IsCompact S := (h_loc_18719 N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.pow_dvd_of_mem_sup_span S := C.left_integral_valuation_presentation.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.pow_dvd_of_mem_sup_span y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, h_mem_2249⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, h_loc_4094, -, -⟩ := exists_unit_level_representative hL h_loc_12706 h_loc_18719 C hφ hy 0
    rw [h_loc_4094, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := exists_unit_level_representative hL h_loc_12706 h_loc_18719 C hφ hy V
    have hf : 0 ≤ measurable_fiber_integral_sum y V := hu ▸ hyperbolic_bound_nonneg u
    have h_le_1201 : ∑ i, ∑ j, ‖C.pow_dvd_of_mem_sup_span y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h_mem_2249 y₀ hy₀)
    have h_loc_15475 := hb₂ y₀ hy₀
    have hsq := norm_coord_sq_le_energy u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y₀)) u| ≤ (∑ i, ∑ j, ‖C.pow_dvd_of_mem_sup_span y₀ i j‖) * exists_bounded_radical_certificate u := quadratic_coeff_abs_le _ _
        _ ≤ b₃ * exists_bounded_radical_certificate u := mul_le_mul_of_nonneg_right h_le_1201 hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |mem_weight_subgroup_of_block_diagonal φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := abs_second_variation_le _ _ _
        _ ≤ b₂ / 2 * exists_bounded_radical_certificate u := by
            have := mul_le_mul h_loc_15475 hsq (sq_nonneg _) ((norm_nonneg _).trans h_loc_15475)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end w_arith.Hyperbolic_1.Log_1.AnalyticExtension_2
