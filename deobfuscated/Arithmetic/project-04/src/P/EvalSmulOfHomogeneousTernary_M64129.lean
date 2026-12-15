import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.HyperbolicBoundNonneg_M39666
import P.ContinuousHermitianPotential_M49634

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticPairBounds

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.AnalyticNeighborhood

variable {N n : ℕ}

private lemma eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : Space_1 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma quadratic_value_smul_eq_sq_mul (a : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (a • y) = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma inner_product_diagonal_scaling {k : ℕ} (l : Fin k → ℂ) (B : Fin k → Space_1 N) :
    sum_100 (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * sum_100 B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold sum_100
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem analytic_family_mono {C : Pair N n} {T T' : ℝ} {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R}
    {L : ℂ → Fin (n + 1) → Space_1 C.P} (h : C.complex_coordinate_family_condition_1 T X c L) (hT : T ≤ T') : C.complex_coordinate_family_condition_1 T' X c L :=
  ⟨h.1, growth_bound_mono h.2.1 hT, growth_bound_mono h.2.2.1 hT, growth_bound_mono h.2.2.2 hT⟩

theorem analytic_growth_bound_apply {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : analytic_growth_bound T b) (i : ι) :
    analytic_growth_bound T (fun z => b z i) := by
  have pri_105 : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨pri_105, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have has_deriv_at_radial_eval : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [has_deriv_at_radial_eval]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((pri_105.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have norm_inv_two_mul_i_le_one : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 norm_inv_two_mul_i_le_one measurableSet_ball exists_ad_nilpotent_eigenvector_of_row_pairings).trans hb.2.2

theorem analytic_on_coordinate_binop {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → Space_1 N} {w : ℂ → Space_1 R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => coordinate_representation_binop σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [coordinate_representation_binop]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem deriv_smul_at_zero_1 {w : ℂ → Space_1 N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem analytic_bound_smul {C : Pair N n} {x : Space_1 N} {v : ℝ} (h : C.has_analytic_bound x v) {a : ℂ} (ha : a ≠ 0) :
    C.has_analytic_bound (a • x) v := by
  intro c
  obtain ⟨hf, wed_100, h_mem_399⟩ := C.degrees
  set d : Fin n → Space_1 C.R := fun j => a ^ C.e • c j with hd
  have coefficient_linear_map_3 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (w : Space_1 R) (t : ℂ),
      coordinate_representation_binop σ y (t • w) = t • coordinate_representation_binop σ y w := by
    intro R P σ y w t
    funext l
    simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_loc_7392 : ∀ w : Space_1 C.R, coordinate_representation_binop C.field (a • x) w = a ^ C.e • coordinate_representation_binop C.field x w := by
    intro w
    funext l
    simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_homogeneous_ternary (hf i l)]
    ring
  have com_102 : ∀ w : Space_1 C.R, coordinate_representation_binop C.value (a • x) w = a ^ (C.e + C.k) • coordinate_representation_binop C.value x w := by
    intro w
    funext l
    simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_homogeneous_ternary (wed_100 i l)]
    ring
  have hV : C.specialization_at_marked_point (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.specialization_at_marked_point x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.specialization_at_marked_point, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact eval_smul_of_homogeneous_ternary (h_mem_399 l) a x
    · simp only [Pair.specialization_at_marked_point, Fin.cons_succ, com_102, hd, coefficient_linear_map_3, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => coordinate_representation_binop C.field (a • x) (c j)) : Fin (n + 1) → Space_1 N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => coordinate_representation_binop C.field x (d j)) : Fin (n + 1) → Space_1 N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [h_loc_7392, hd, coefficient_linear_map_3]
  rw [hV, inner_product_diagonal_scaling, hF, inner_product_diagonal_scaling, quadratic_value_smul_eq_sq_mul]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * sum_100 (C.specialization_at_marked_point x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * exists_bounded_radical_certificate x ^ ((n + 1) * C.k) *
          sum_100 (Fin.cons x fun j => coordinate_representation_binop C.field x (d j) : Fin (n + 1) → Space_1 N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma hermitian_potential_smul_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space_1 k) :
    exists_hermitian_quadratic_potential H (c • V) = ‖c‖ ^ 2 * exists_hermitian_quadratic_potential H V := by
  unfold exists_hermitian_quadratic_potential
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_hermitian_potential {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space_1 k => exists_hermitian_quadratic_potential (Matrix.of p.1) p.2 := by
  unfold exists_hermitian_quadratic_potential
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma matrix_differential_expansion (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y V : Space_1 N) :
    C.gram_form_eq_quadratic_of_sum δ φ y V - C.gram_form_eq_quadratic_of_sum 0 φ y V = δ * (exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V + measurable_fiber_integral_sum y V) := by
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  ring

private lemma continuous_on_analytic_disk (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_loc_1738, h_mem_1209⟩ := (formHeight_1 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_loc_1738.comp hX.continuousOn hXC
  refine (continuous_hermitian_potential.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_mem_1209 (X z) (hXC z hz)).2 (deriv X z))

private lemma integral_bound_on_closed_ball (formHeight_1 : DifferentialExactnessHypotheses) (h_arg_10657 : analytic_differential_hypothesis_1) (C : ConeMatrixWitness N n) (δ : ℝ)
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuous_on_analytic_disk formHeight_1 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (IntegrableDerivatives.integrable_log_unit_ball h_arg_10657).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem analytic_bound_of_differential_exactness (formHeight_1 : DifferentialExactnessHypotheses) (h_loc_12706 : PrimeFamilyEstimates) (h_loc_18719 : analytic_section_differentiability_condition) (h_loc_6447 : analytic_derivative_condition_3) (C : ConeMatrixWitness N n)
    {δ : ℝ} {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {Y : ℂ → Space_1 N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (h_le_2627 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.homogeneous_system_of_integral_extension)
    (h_le_3682 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.paired_bounds_of_parity_reduction) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.BoundedAdjointLattice x (fun z => e z • Y z)) ∧
    C.complex_curve_bound δ φ (fun z => e z • Y z) = C.complex_curve_bound δ φ Y ∧
    measurable_fiber_integral_sum (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = measurable_fiber_integral_sum (Y 0) (deriv Y 0) := by
  have int_109 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.homogeneous_system_of_integral_extension := fun z hz =>
    (((h_loc_18719 N n C.toCone).2.2 (Y z) (h_le_2627 z hz)).1 (e z) (he0 z hz)).1
  have h_loc_5685 : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.paired_bounds_of_parity_reduction := fun z hz =>
    ((h_loc_6447 N n C.toPair (Y z) (h_le_2627 z (ball_subset_closedBall hz))).2.2.1 (h_le_3682 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (int_109 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      h_loc_5685⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => exists_bounded_radical_certificate (deriv (fun z => e z • Y z) z) / exists_bounded_radical_certificate (e z • Y z)) (closedBall 0 1) :=
      (continuous_complex_coordinate_function.comp_continuousOn int_109.deriv.continuousOn).div
        (continuous_complex_coordinate_function.comp_continuousOn int_109.continuousOn) fun z hz => (radical_bound_pos_of_unit (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (formHeight_1 N n C δ φ hφ).2.1
    unfold ConeMatrixWitness.complex_curve_bound
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_le_2627 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_loc_12706 N 0).2 (Y 0) (h_le_2627 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem analytic_cone_matrix_estimate (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {X : ℂ → Space_1 N} {b : ℂ → Fin n → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_loc_1738, hH⟩ := (formHeight_1 N n C δ φ hφ).1
  have h_loc_20819 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_loc_8274 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_cont_93 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_loc_1738.comp h_loc_8274 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_hermitian_potential (k := N)).comp_continuousOn (h_cont_93.prodMk hV)
    refine (hQ.mono h_loc_20819).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_loc_20819 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have coordinate_height_bound_one : ‖z‖ = 1 := by simpa using hz
    have h_loc_21766 := hXC z (h_loc_20819 hz)
    calc ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (z • b z j) = ∑ j, C.gram_form_eq_quadratic_of_sum δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_loc_21766).2, (hH (X z) h_loc_21766).2, hermitian_potential_smul_2, coordinate_height_bound_one, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem analytic_vector_bound (formHeight_1 : DifferentialExactnessHypotheses) (h_loc_12706 : PrimeFamilyEstimates) (h_arg_10657 : analytic_differential_hypothesis_1) (C : ConeMatrixWitness N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {X : ℂ → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    C.complex_curve_bound 0 φ X ≤ C.complex_curve_bound δ φ X := by
  unfold ConeMatrixWitness.complex_curve_bound
  refine setIntegral_mono_on (integral_bound_on_closed_ball formHeight_1 h_arg_10657 C 0 hφ hX hXC)
    (integral_bound_on_closed_ball formHeight_1 h_arg_10657 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have exh_100 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.left_integral_valuation_presentation.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ measurable_fiber_integral_sum (X z) (deriv X z) := (((h_loc_12706 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_differential_expansion C δ φ (X z) (deriv X z)
  have h2 : C.gram_form_eq_quadratic_of_sum 0 φ (X z) (deriv X z) ≤ C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem analytic_linear_system_estimate (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ)
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.Dua_100 (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ sum_100 (C.specialization_at_marked_point (X z) (c z))) :
    -Real.log (sum_100 (C.specialization_at_marked_point (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (exists_bounded_radical_certificate (X 0)) ≤
      φ (X 0) + C.complex_curve_bound 0 φ X := by
  have hchar := (formHeight_1 N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.box_approximation_bound 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < sum_100 (C.specialization_at_marked_point (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (sum_100 (C.specialization_at_marked_point (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.box_approximation_bound, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.box_approximation_bound, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end w_arith.Hyperbolic_1.Log_1.AnalyticPairBounds
