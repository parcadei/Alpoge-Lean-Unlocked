import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticFrechetDerivative

open w_arith.Hyperbolic_1

variable {N : ℕ}

theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem cont_diff_radical_certificate : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem cont_diff_at_star_dot_product {Y W : ℂ → Space_1 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem cont_diff_at_pairing_of_ne_zero {Y W : ℂ → Space_1 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => measurable_fiber_integral_sum (Y t) (W t)) z := by
  unfold measurable_fiber_integral_sum
  have h_le_5311 : ContDiffAt ℝ 2 (fun t => exists_bounded_radical_certificate (Y t)) z := cont_diff_radical_certificate.contDiffAt.comp z hY
  have polynomial_compatibility_6 : ContDiffAt ℝ 2 (fun t => exists_bounded_radical_certificate (W t)) z := cont_diff_radical_certificate.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (cont_diff_at_star_dot_product hY hW)
  exact ((h_le_5311.mul polynomial_compatibility_6).sub hd).div (h_le_5311.pow 2) (pow_ne_zero 2 (radical_bound_pos_of_unit h0).ne')

theorem twice_differentiable_log_value {Y : ℂ → Space_1 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (exists_bounded_radical_certificate (Y t))) z :=
  (cont_diff_radical_certificate.contDiffAt.comp z hY).log (radical_bound_pos_of_unit h0).ne'

theorem fderiv_complex_of_real {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem conjugate_real_transform {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    directional_derivative (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (exists_real_invertible_intertwiner (fun t => (f t : ℂ)) z 1) := by
  simp only [directional_derivative, exists_real_invertible_intertwiner, fderiv_complex_of_real hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem complex_cast_second_derivative {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    directional_derivative (fun t => exists_real_invertible_intertwiner (fun s => (f s : ℂ)) t 1) z 1 = (mem_weight_subgroup_of_block_diagonal f z 1 : ℂ) := by
  have exi_115 : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => exists_real_invertible_intertwiner (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [exi_115] with t ht
    simp only [exists_real_invertible_intertwiner, fderiv_complex_of_real ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [directional_derivative, heq.fderiv_eq, hB.fderiv, mem_weight_subgroup_of_block_diagonal]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem derivative_log_det (hL : matrix_analyticity_hypothesis) (hR : PrimeFamilyEstimates) {X : ℂ → Space_1 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (X t))) z 1 = measurable_fiber_integral_sum (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) (X z) :=
    cont_diff_radical_certificate.contDiffAt.log (radical_bound_pos_of_unit h0).ne'
  have h := hL.2.1 ℂ (Space_1 N) (fun y => Real.log (exists_bounded_radical_certificate y)) X z 1 h2 hX
  rw [show (fun t => Real.log (exists_bounded_radical_certificate (X t))) = (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem continuous_at_wirtinger_deriv {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => exists_real_invertible_intertwiner g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [exists_real_invertible_intertwiner]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem continuous_at_directional_derivative {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => directional_derivative g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [directional_derivative]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem cont_diff_at_complex_derivative {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => exists_real_invertible_intertwiner g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [exists_real_invertible_intertwiner]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem hyperbolic_bound_nonneg (y : Space_1 N) : 0 ≤ exists_bounded_radical_certificate y := Finset.sum_nonneg fun _ _ => by positivity

theorem unit_sphere_analytic_bound {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    exists_bounded_radical_certificate (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = exists_bounded_radical_certificate (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, exists_bounded_radical_certificate]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem radial_derivative_nonneg {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (exists_bounded_radical_certificate (X t))) z z := by
  have hlo_158 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (exists_bounded_radical_certificate (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (hyperbolic_bound_nonneg _) (unit_sphere_analytic_bound hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (exists_bounded_radical_certificate (X t))) z :=
    (twice_differentiable_log_value ((hX z hlo_158).contDiffAt.restrict_scalars ℝ) (h_loc_24386 z hlo_158)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset hlo_158 (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem real_part_complex_radial_derivative (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * exists_real_invertible_intertwiner (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have coefficient_linear_map_3 : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) coefficient_linear_map_3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [exists_real_invertible_intertwiner, fderiv_complex_of_real hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem analytic_disk_boundary_estimate (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) (hR : PrimeFamilyEstimates)
    (X V : ℂ → Space_1 N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1 ∧ measurable_fiber_integral_sum (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (exists_real_invertible_intertwiner (fun t => (measurable_fiber_integral_sum (X t) (V t) : ℂ)) z 1 *
        directional_derivative (fun t => (Real.log (exists_bounded_radical_certificate (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, measurable_fiber_integral_sum (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, measurable_fiber_integral_sum (X z) (V z) * measurable_fiber_integral_sum (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => measurable_fiber_integral_sum (X t) (V t) with h_loc_13165
  set l : ℂ → ℝ := fun t => Real.log (exists_bounded_radical_certificate (X t)) with h_arg_66
  set e : ℂ → ℝ := fun t => measurable_fiber_integral_sum (X t) (deriv X t) with h_arg_11472
  set G : ℂ → ℂ := fun t => exists_real_invertible_intertwiner (fun s => (l s : ℂ)) t 1 with h_loc_7129
  set R : ℂ → ℝ := fun t => (exists_real_invertible_intertwiner (fun s => (F s : ℂ)) t 1 * directional_derivative (fun s => (l s : ℂ)) t 1).re
    with h_loc_18331
  have h_loc_24704 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have dimension_eq_1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => cont_diff_at_pairing_of_ne_zero (h_loc_24704 z hz) (hVr z hz) (h_loc_24386 z hz)
  have exc_100 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => twice_differentiable_log_value (h_loc_24704 z hz) (h_loc_24386 z hz)
  have intertwine_transformed_operator : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => cont_diff_at_pairing_of_ne_zero (h_loc_24704 z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (h_loc_24386 z hz)
  have h_mem_2529 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (dimension_eq_1 z hz)
  have h_mem_1896 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (exc_100 z hz)
  have continuous_matrix_eq : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => cont_diff_at_complex_derivative (h_mem_1896 z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((h_mem_2529 z hz).of_le (by norm_num))).mul (continuous_matrix_eq z hz)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ closedBall (0 : ℂ) 1,
      (directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((h_mem_2529 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have wed_100 : HasFDerivAt G (fderiv ℝ G z) z := ((continuous_matrix_eq z hz).differentiableAt (by norm_num)).hasFDerivAt
    have con_105 : directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * directional_derivative G z 1 - G z * directional_derivative (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul wed_100
      unfold directional_derivative
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have h_loc_9611 : directional_derivative G z 1 = (e z : ℂ) := by
      rw [h_loc_7129, complex_cast_second_derivative (exc_100 z hz), derivative_log_det hL hR (hX z hz) (h_loc_24386 z hz)]
    have h_diff_80 := conjugate_real_transform ((dimension_eq_1 z hz).differentiableAt (by norm_num))
    have h_diff_61 : G z = starRingEnd ℂ (directional_derivative (fun t => (l t : ℂ)) z 1) := by
      rw [conjugate_real_transform ((exc_100 z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [con_105, h_loc_9611, h_diff_80, h_diff_61, ← map_mul]
    simp only [h_loc_18331, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have normalized_weight_parameter_eq : ContinuousOn e (closedBall 0 1) := fun z hz => (intertwine_transformed_operator z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (dimension_eq_1 z hz).continuousAt.continuousWithinAt
  have h_le_7125 : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((continuous_at_wirtinger_deriv ((h_mem_2529 z hz).of_le (by norm_num))).mul
      (continuous_at_directional_derivative ((h_mem_1896 z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (continuous_at_directional_derivative (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have house_nonneg_1 : 0 ≤ ∫ z in ball (0 : ℂ) 1, (directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have twisted_real_part_cosine_bound := integral_re hdi
    simp only [RCLike.re_to_complex] at twisted_real_part_cosine_bound
    rw [twisted_real_part_cosine_bound, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [real_part_complex_radial_derivative _ ((exc_100 t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := radial_derivative_nonneg hX h_loc_24386 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have h_loc_24305 : ∫ z in ball (0 : ℂ) 1, (directional_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => exists_ad_nilpotent_eigenvector_of_row_pairings z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have h_loc_4851 : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul normalized_weight_parameter_eq
    rw [integral_sub (hI _ h_loc_4851) (hI _ h_le_7125)]
    have h_loc_24996 : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [h_loc_24996, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul normalized_weight_parameter_eq))
      (hI (fun z => F z * e z) (hFc.mul normalized_weight_parameter_eq)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end w_arith.Hyperbolic_1.uniform_comparison_condition_1.AnalyticFrechetDerivative
