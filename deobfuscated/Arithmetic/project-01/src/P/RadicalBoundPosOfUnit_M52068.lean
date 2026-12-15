import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.MeasureContinuity_8

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

def regular_away_from_pole_criterion (q : Space_1 N → ℝ) (j k : Fin N) : ℂ :=
  ((q (drop_nonpos_of_zero_direction j + drop_nonpos_of_zero_direction k) - q (drop_nonpos_of_zero_direction j - drop_nonpos_of_zero_direction k) : ℝ) : ℂ) / 4 -
    I * ((q (drop_nonpos_of_zero_direction j + I • drop_nonpos_of_zero_direction k) - q (drop_nonpos_of_zero_direction j - I • drop_nonpos_of_zero_direction k) : ℝ) : ℂ) / 4

theorem recover_hermitian_matrix {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (regular_away_from_pole_criterion fun V => exists_hermitian_quadratic_potential A V) = A := by
  have key : ∀ w : Space_1 N, ((exists_hermitian_quadratic_potential A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [exists_hermitian_quadratic_potential]
    · simpa [exists_hermitian_quadratic_potential] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, regular_away_from_pole_criterion, Complex.ofReal_sub, key]
  simp [drop_nonpos_of_zero_direction, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma cont_diff_radical_certificate : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem gram_form_eq_hermitian_potential (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.gram_form_eq_quadratic_of_sum δ φ y V = exists_hermitian_quadratic_potential A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, h_mem_542⟩ := hL.1 N (fun z => Real.log (exists_bounded_radical_certificate z)) y
    (cont_diff_radical_certificate.contDiffAt.log (radical_bound_pos_of_unit hy0).ne')
  obtain ⟨L, h_loc_25219, h_loc_13970⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.pow_dvd_of_mem_sup_span y)).IsHermitian := (C.left_integral_valuation_presentation.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.pow_dvd_of_mem_sup_span y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add h_loc_25219, fun V => ?_⟩
  rw [ConeMatrixWitness.gram_form_eq_quadratic_of_sum, ← (((h_loc_12706 N 0).2 y hy0).2 V).1, h_mem_542, h_loc_13970]
  simp only [exists_hermitian_quadratic_potential, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem continuous_on_analytic_disk (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) (V : Space_1 N) :
    ContinuousOn (fun y => C.gram_form_eq_quadratic_of_sum δ φ y V) C.homogeneous_system_of_integral_extension := by
  have hsub : C.homogeneous_system_of_integral_extension ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.pow_dvd_of_mem_sup_span y i j) C.homogeneous_system_of_integral_extension := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.left_integral_valuation_presentation.1)
  have hK : ContinuousOn (fun y => exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V) C.homogeneous_system_of_integral_extension := by
    unfold exists_hermitian_quadratic_potential Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := cont_diff_radical_certificate.continuous
  have hF : ContinuousOn (fun y => measurable_fiber_integral_sum y V) C.homogeneous_system_of_integral_extension := by
    unfold measurable_fiber_integral_sum
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (radical_bound_pos_of_unit hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => mem_weight_subgroup_of_block_diagonal φ y V) C.homogeneous_system_of_integral_extension := by
    unfold mem_weight_subgroup_of_block_diagonal
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end w_arith.Hyperbolic_1.Log_1.MeasureContinuity_8
