import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577
import P.WeightedNormMulLe_M65134
import P.CommonDenominatorNonzero_M39109
import P.RadicalBoundPosOfUnit_M47531
import P.PolynomialFamilySubstitution_M80865

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticDerivative_7

open MultivariatePolynomialMeasure PolynomialSpaceCoordinates

variable {N n R : ℕ}


private theorem analytic_at_mv_polynomial_eval_1 {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem analytic_at_det_1 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem analytic_at_inverse_entry {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analytic_at_det_1 h).inv hd).mul (analytic_at_det_1 fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem cont_diff_radical_certificate {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (exists_bounded_radical_certificate : Space_1 k → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem radical_bound_pos_of_unit {k : ℕ} {v : Space_1 k} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem hermitian_potential_congruence {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Space_1 k) : exists_hermitian_quadratic_potential (S.conjTranspose * M * S) x = exists_hermitian_quadratic_potential M (S.mulVec x) := by
  unfold exists_hermitian_quadratic_potential
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem hermitian_gram_apply {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : Space_1 k) :
    exists_hermitian_quadratic_potential (U.conjTranspose * U) x = exists_bounded_radical_certificate (U.mulVec x) := by
  have h := hermitian_potential_congruence U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold exists_hermitian_quadratic_potential exists_bounded_radical_certificate
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem hermitian_potential_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : Space_1 k} (hx : x ≠ 0) :
    0 < exists_hermitian_quadratic_potential M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem second_form_add {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    mem_weight_subgroup_of_block_diagonal (fun x => u x + w x) z 1 = mem_weight_subgroup_of_block_diagonal u z 1 + mem_weight_subgroup_of_block_diagonal w z 1 := by
  have exi_115 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_loc_24253 hwx
    exact fderiv_add (h_loc_24253.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_loc_24226 : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [exi_115.fderiv_eq, fderiv_add hdu h_loc_24226]
  simp only [add_apply]
  ring

private theorem second_form_const_mul (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    mem_weight_subgroup_of_block_diagonal (fun x => a * u x) z 1 = a * mem_weight_subgroup_of_block_diagonal u z 1 := by
  have exi_115 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x h_loc_24253
    exact fderiv_const_mul (h_loc_24253.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [exi_115.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem cont_diff_at_of_coordinates {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Space_1 k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (wed_100 : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => exists_hermitian_quadratic_potential (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (wed_100 i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (wed_100 j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem exists_uniform_growth_exponent_1 (h_loc_12706 : PrimeFamilyEstimates) (h_loc_18719 : analytic_section_differentiability_condition) (h_loc_21774 : analytic_derivative_condition_65) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → Space_1 N) (η : ℂ → Space_1 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.homogeneous_system_of_integral_extension →
        -(β : ℝ) * measurable_fiber_integral_sum (X z) (deriv X z) ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X t)) (η t))) z 1 := by
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := AnalyticIntegration.polynomial_family_substitution h_loc_18719 h_loc_21774 hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη hlt_103 h_loc_21766 => le_trans ?_ (hb X η z hX hη hlt_103 h_loc_21766)⟩
  have hf : 0 ≤ measurable_fiber_integral_sum (X z) (deriv X z) := (((h_loc_12706 N 0).2 (X z) h_loc_21766.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem analytic_family_composition_estimate (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) (h_loc_12706 : PrimeFamilyEstimates) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → Space_1 N) (η : ℂ → Space_1 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.homogeneous_system_of_integral_extension →
        -(β : ℝ) * measurable_fiber_integral_sum (X z) (deriv X z) ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N}
    (hX : C.analytic_frame_condition T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (polynomial_pairing_matrix σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (dif_105 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_subset_144 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (polynomial_pairing_matrix σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      exists_bounded_radical_certificate (X z) ^ β * exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix σ c L X z)) w ≤ exists_bounded_radical_certificate ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [exists_hermitian_quadratic_potential, exists_bounded_radical_certificate]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (dif_105 t ht)
  set V : Space_1 n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → Space_1 R := fun t => (exists_embedding_tensor_retraction σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have h_mem_1423 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.homogeneous_system_of_integral_extension := fun t ht => (hX.1 t ht).1.1
  have h_mem_2113 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (h_mem_1423 t ht).1
  have h_loc_16538 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < exists_bounded_radical_certificate (X t) := fun t ht => radical_bound_pos_of_unit (h_mem_2113 t ht)
  have h_mem_1742 : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X t)) (η t) =
      exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (hermitian_potential_congruence _ _ _).symm
  have h_mem_1226 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact hermitian_potential_pos (hpd t ht) (h_mem_1742 t ht)
  have h_mem_1675 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have h_mem_1355 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have h_mem_1269 : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have h_mem_1489 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, exists_embedding_tensor_retraction, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (analytic_at_inverse_entry (h_mem_1269 t ht) (dif_105 t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h_mem_1355 t ht) a.succ) k).mul (analytic_at_mv_polynomial_eval_1 (h_mem_1675 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (h_mem_1675 t ht).contDiffAt.restrict_scalars ℝ
  have h_loc_1915 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X s)) (η s)) t := by
    intro t ht
    have h_loc_16015 : ContDiffAt ℝ ∞ (fun s => fun i j => eval_polynomial_matrix c (X s) i j) t :=
      ((PolynomialMeasure_6.cont_diff_on_eval_polynomial_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds (h_mem_2113 t ht))).comp t (hXC t ht)
    refine (cont_diff_at_of_coordinates (M := fun s => eval_polynomial_matrix c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 h_loc_16015 i) j)
      fun i => contDiffAt_pi.1 ((h_mem_1489 t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have twice_const_le : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => exists_bounded_radical_certificate (X s)) t := fun t ht =>
    cont_diff_radical_certificate.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X s)) (η s)) + (β : ℝ) * Real.log (exists_bounded_radical_certificate (X s)) with hu
  have h_mem_1737 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((h_loc_1915 t ht).log (h_mem_1226 t ht).ne').add (contDiffAt_const.mul ((twice_const_le t ht).log (h_loc_16538 t ht).ne'))
  have h_loc_1296 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ mem_weight_subgroup_of_block_diagonal u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (h_loc_1915 t ht').log (h_mem_1226 t ht').ne'
    have h2 := (twice_const_le t ht').log (h_loc_16538 t ht').ne'
    rw [hu, second_form_add h1 (contDiffAt_const.mul h2), second_form_const_mul _ h2]
    have exh_100 : mem_weight_subgroup_of_block_diagonal (fun s => Real.log (exists_bounded_radical_certificate (X s))) t 1 = measurable_fiber_integral_sum (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) (X t) :=
        cont_diff_radical_certificate.contDiffAt.log (h_loc_16538 t ht').ne'
      have h3 := hL.2.1 ℂ (Space_1 N) (fun y => Real.log (exists_bounded_radical_certificate y)) X t 1 hf (h_mem_1675 t ht')
      rw [show (fun s => Real.log (exists_bounded_radical_certificate (X s))) = (fun y : Space_1 N => Real.log (exists_bounded_radical_certificate y)) ∘ X from rfl, h3]
      exact (((h_loc_12706 N 0).2 (X t) (h_mem_2113 t ht')).2 (deriv X t)).1
    rw [exh_100]
    have hlt_103 : η t ≠ 0 := by
      intro h0
      have h4 := h_mem_1226 t ht'
      rw [h0] at h4
      simp [exists_hermitian_quadratic_potential] at h4
    have h5 := hβ X η t (h_mem_1675 t ht') (h_mem_1489 t ht') hlt_103 (h_mem_1423 t ht')
    linarith
  have noe_100 : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (exists_bounded_radical_certificate V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← h_subset_144 t ht, hermitian_gram_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := AnalyticFunction.closed_ball_bound_of_sphere_bound hL hG h_mem_1737 h_loc_1296 noe_100 z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := h_mem_1226 z₀ hz₀
  rw [hqz] at hpos
  have h_loc_2442 : Real.log (exists_hermitian_quadratic_potential (Matrix.of (polynomial_pairing_matrix σ c L X z₀)) w) + (β : ℝ) * Real.log (exists_bounded_radical_certificate (X z₀)) ≤
      Real.log (exists_bounded_radical_certificate V) := by
    have abv_100 : u z₀ = Real.log (exists_hermitian_quadratic_potential (eval_polynomial_matrix c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (exists_bounded_radical_certificate (X z₀)) := rfl
    rw [abv_100, hqz] at hmax
    exact hmax
  have h_lt_887 : 0 < exists_bounded_radical_certificate V := radical_bound_pos_of_unit hV0
  have ten_101 : 0 < exists_bounded_radical_certificate (X z₀) ^ β := pow_pos (h_loc_16538 z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' ten_101.ne'] at h_loc_2442
  have h7 := (Real.log_le_log_iff (mul_pos hpos ten_101) h_lt_887).1 h_loc_2442
  linarith

end w_arith.Hyperbolic_1.AnalyticDerivative_7
