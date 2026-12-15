import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577
import P.WeightedNormMulLe_M65134
import P.RadicalBoundPosOfUnit_M47531
import P.ContDiffRadicalCertificate_M19624
import P.EvalSmulOfHomogeneous_M19806
import P.HermitianPotentialPos_M46212
import P.ContDiffRadicalCertificate_M51161

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.SmoothHomogeneousForms

open MultivariatePolynomialMeasure PolynomialSpaceCoordinates

variable {N R : ℕ}


private theorem radical_ne_zero_1 {y : Space_1 N} (hy : y ≠ 0) : exists_bounded_radical_certificate y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem quadratic_value_smul_eq_sq_mul (a : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (a • y) = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_sq_le_coordinate_bound (y : Space_1 N) : ‖y‖ ^ 2 ≤ exists_bounded_radical_certificate y := by
  have h0 : 0 ≤ exists_bounded_radical_certificate y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (exists_bounded_radical_certificate y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = exists_bounded_radical_certificate y := Real.sq_sqrt h0

private theorem coordinate_transform_smul_1 {a : ℂ} (ha : a ≠ 0) (y : Space_1 N) (l : Fin N) : coordinate_transform_2 (a • y) l = coordinate_transform_2 y l := by
  funext k
  simp only [coordinate_transform_2, Pi.smul_apply, smul_eq_mul, quadratic_value_smul_eq_sq_mul, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (exists_bounded_radical_certificate y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem weighted_norm_smul_1 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space_1 N) :
    weighted_norm_mul_le σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * weighted_norm_mul_le σ c y := by
  unfold weighted_norm_mul_le
  have wed_100 : ∀ l, (fun i => coordinate_transform_2 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => coordinate_transform_2 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [coordinate_transform_smul_1 ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [AnalyticMaps.eval_smul_of_homogeneous (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [wed_100, HermitianPositivity.hermitian_potential_smul_2, PolynomialMeasure_6.eval_polynomial_matrix_smul c ha, ← Finset.mul_sum, quadratic_value_smul_eq_sq_mul, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (exists_bounded_radical_certificate y) 0 with h | h
  · simp [h]
  · field_simp

private theorem weighted_norm_twice_differentiable_at (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space_1 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (weighted_norm_mul_le σ c) y := by
  have h_loc_16538 : ContDiffAt ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) y := MatrixNormEstimates.cont_diff_radical_certificate.contDiffAt
  have h_loc_5915 : ContDiffAt ℝ 2 (fun x : Space_1 N => ((exists_bounded_radical_certificate x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y h_loc_16538
  have h_loc_15908 : ContDiffAt ℝ 2 (fun x : Space_1 N => (((exists_bounded_radical_certificate x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (h_loc_16538.inv (radical_ne_zero_1 hy))
  have h_loc_18213 : ∀ k, ContDiffAt ℝ 2 (fun x : Space_1 N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : Space_1 N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (h_loc_18213 k)
  have height_bihomogeneous_le : ∀ l k, ContDiffAt ℝ 2 (fun x : Space_1 N => coordinate_transform_2 x l k) y := by
    intro l k
    have : (fun x : Space_1 N => coordinate_transform_2 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((exists_bounded_radical_certificate x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [coordinate_transform_2, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((h_loc_18213 l).mul (hconj k)).mul h_loc_15908)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : Space_1 N => MvPolynomial.eval x p) y :=
    fun p => ((AnalyticMaps.analytic_at_mv_polynomial_eval_1 p y).contDiffAt).restrict_scalars ℝ
  have h_loc_16015 : ContDiffAt ℝ 2 (fun x : Space_1 N => fun i j => eval_polynomial_matrix c x i j) y :=
    ((PolynomialMeasure_6.cont_diff_on_eval_polynomial_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : Space_1 N =>
      ∑ l, exists_hermitian_quadratic_potential (eval_polynomial_matrix c x) fun i => coordinate_transform_2 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine MatrixNormEstimates.cont_diff_at_of_coordinates (G := fun x i j => eval_polynomial_matrix c x i j) h_loc_16015 ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (height_bihomogeneous_le l k).mul (heval _)
  exact hsum.div h_loc_16538 (radical_ne_zero_1 hy)

private def cocycle_error (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × Space_1 N) : ℝ :=
  ‖q.1‖ ^ 2 * (exists_bounded_radical_certificate q.2 ^ β * weighted_norm_mul_le σ c q.2)

private theorem twice_cont_diff_at_of_ne_zero (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × Space_1 N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (cocycle_error σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × Space_1 N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × Space_1 N => exists_bounded_radical_certificate q.2 ^ β) q :=
    (MatrixNormEstimates.cont_diff_radical_certificate.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × Space_1 N => weighted_norm_mul_le σ c q.2) q :=
    (weighted_norm_twice_differentiable_at σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem successor_polynomial_smul {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : Space_1 N) :
    cocycle_error σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * cocycle_error σ c (b + 1) (w, y) := by
  simp only [cocycle_error, weighted_norm_smul_1 hσ c ha, quadratic_value_smul_eq_sq_mul]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem is_compact_closed_ball_prod_level_set :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : Space_1 N | exists_bounded_radical_certificate y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (MatrixNormEstimates.cont_diff_radical_certificate (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Space_1 N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sq_le_coordinate_bound y
    rw [show exists_bounded_radical_certificate y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem exists_uniform_analytic_estimate (hL : matrix_analyticity_hypothesis) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → Space_1 N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → exists_bounded_radical_certificate (X z) ≤ 1 → ‖z‖ ≤ 1 →
      mem_weight_subgroup_of_block_diagonal (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ (b + 1) * weighted_norm_mul_le σ c (X t))) z 1 ≤
        K * (1 + exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) := by
  obtain ⟨K, hK0, hK⟩ := AnalyticContinuation_2.exists_uniform_quadratic_bound (f := cocycle_error σ c (b + 1)) is_compact_closed_ball_prod_level_set
    fun q hq => twice_cont_diff_at_of_ne_zero σ c (b + 1) fun h0 => by
      have h1 : exists_bounded_radical_certificate q.2 = 1 := hq.2
      rw [h0] at h1
      simp [exists_bounded_radical_certificate] at h1
  refine ⟨K, hK0, fun X z hX h_loc_21766 hX1 hz => ?_⟩
  set ν := exists_bounded_radical_certificate (X z) with hν
  have h_loc_5653 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (radical_ne_zero_1 h_loc_21766).symm
  have hq : 0 ≤ exists_bounded_radical_certificate (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h_loc_5653.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h_loc_5653.le, inv_mul_cancel₀ h_loc_5653.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × Space_1 N := fun t => (t, a • X t) with hY
  have h_loc_24996 : (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ (b + 1) * weighted_norm_mul_le σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (cocycle_error σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, successor_polynomial_smul hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * cocycle_error σ c (b + 1) (t, X t)) =
        cocycle_error σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [cocycle_error]
  have h_mem_543 : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have h_loc_12204 : (Y z).2 ≠ 0 := smul_ne_zero ha0 h_loc_21766
  have h_loc_23163 : ContDiffAt ℝ 2 (cocycle_error σ c (b + 1)) (Y z) := twice_cont_diff_at_of_ne_zero σ c (b + 1) h_loc_12204
  have hcomp : ContDiffAt ℝ 2 (cocycle_error σ c (b + 1) ∘ Y) z :=
    h_loc_23163.comp z (h_mem_543.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((cocycle_error σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [h_loc_24996, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × Space_1 N) _ Y z 1 h_loc_23163 h_mem_543]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : Space_1 N | exists_bounded_radical_certificate y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show exists_bounded_radical_certificate (a • X z) = 1
    rw [quadratic_value_smul_eq_sq_mul, hnorm]
  have h_loc_9611 := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have wed_100 : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + exists_bounded_radical_certificate (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ exists_bounded_radical_certificate (deriv X z) / ν := by
      refine (norm_sq_le_coordinate_bound _).trans ?_
      have h2 : ‖a‖ ^ 2 * exists_bounded_radical_certificate (deriv X z) * ν = exists_bounded_radical_certificate (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [quadratic_value_smul_eq_sq_mul, le_div_iff₀ h_loc_5653, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have ten_101 : ν ^ (b + e) ≤ 1 := pow_le_one₀ h_loc_5653.le hX1
  have h_le_7371 : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + exists_bounded_radical_certificate (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * mem_weight_subgroup_of_block_diagonal (cocycle_error σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + exists_bounded_radical_certificate (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (h_loc_9611.trans (mul_le_mul_of_nonneg_left wed_100 hK0)) h_le_7371
    _ ≤ K * (1 + exists_bounded_radical_certificate (deriv X z) / ν) := by nlinarith

private theorem integrable_on_unit_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => mem_weight_subgroup_of_block_diagonal u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => mem_weight_subgroup_of_block_diagonal u x 1) z := by
    unfold mem_weight_subgroup_of_block_diagonal
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem exists_uniform_analytic_matrix_bound (hL : matrix_analyticity_hypothesis) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → Space_1 N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ exists_bounded_radical_certificate (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ β * weighted_norm_mul_le σ c (X t))) z 1 ≤
          A * (1 + lattice_weight_sum X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := exists_uniform_analytic_estimate hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX h_loc_24386 => ?_⟩
  have h_loc_891 : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := (MatrixNormEstimates.cont_diff_radical_certificate (n := 0)).continuous
  have hfc : ContinuousOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => exists_bounded_radical_certificate (deriv X z)) z := h_loc_891.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => exists_bounded_radical_certificate (X z)) z := h_loc_891.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (radical_ne_zero_1 (h_loc_24386 z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ (b + 1) * weighted_norm_mul_le σ c (X t))) z := fun z hz =>
    (twice_cont_diff_at_of_ne_zero σ c (b + 1) (h_loc_24386 z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have h_integrable_63 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ lattice_weight_sum X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ (b + 1) * weighted_norm_mul_le σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) := by
        refine setIntegral_mono_on (integrable_on_unit_ball hG) ((h_integrable_63.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (h_loc_24386 z (ball_subset_closedBall hz)).1
            (h_loc_24386 z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + lattice_weight_sum X) := by
        rw [integral_const_mul, integral_add h_integrable_63 hfi]
        simp [lattice_weight_sum, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + lattice_weight_sum X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end w_arith.Hyperbolic_1.SmoothHomogeneousForms
