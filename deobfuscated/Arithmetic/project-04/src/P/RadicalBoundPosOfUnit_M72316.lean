import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.HyperbolicDifferentiation_1

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma block_diagonal_weight_relation {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    mem_weight_subgroup_of_block_diagonal (fun t => a * f t - b * g t + h t) z v = a * mem_weight_subgroup_of_block_diagonal f z v - b * mem_weight_subgroup_of_block_diagonal g z v + mem_weight_subgroup_of_block_diagonal h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma cont_diff_at_inner_product_bound {k : ℕ} {B : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => sum_100 (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold sum_100
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma twice_differentiable_log_value {y : Space_1 N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (exists_bounded_radical_certificate w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : Space_1 N => exists_bounded_radical_certificate w) y := by
    unfold exists_bounded_radical_certificate
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (radical_bound_pos_of_unit hy).ne'

private lemma analytic_at_specialization (C : Pair N n) {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {z : ℂ}
    (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.specialization_at_marked_point (X t) (c t)) z := by
  have h_loc_15161 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 hX
  have exists_mvpolynomial_of_bivariate : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_loc_15161 p
  have hci : ∀ j i, AnalyticAt ℂ (fun t => c t j i) z := fun j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j)
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun l => ?_
  induction a using Fin.cases with
  | zero => simpa [Pair.specialization_at_marked_point] using exists_mvpolynomial_of_bivariate (C.euler l)
  | succ j =>
    simp only [Pair.specialization_at_marked_point, Fin.cons_succ, coordinate_representation_binop]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (hci j i).mul (exists_mvpolynomial_of_bivariate (C.value i l)) using 1
    ext t
    simp [Finset.sum_apply]

theorem analytic_matrix_estimate (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) (X : ℂ → Space_1 N) (c : ℂ → Fin n → Space_1 C.R) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) (hB : ∀ᶠ t in 𝓝 z, C.Dua_100 (X t) (c t)) :
    ContDiffAt ℝ 2 (fun t => C.box_approximation_bound δ φ (X t) (c t)) z ∧
      mem_weight_subgroup_of_block_diagonal (fun t => C.box_approximation_bound δ φ (X t) (c t)) z 1 = C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z) := by
  have hB0 := hB.self_of_nhds
  have h_loc_21766 : X z ≠ 0 := hB0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_loc_18732 : ContDiffAt ℝ 2 (fun t => C.specialization_at_marked_point (X t) (c t)) z :=
    ((analytic_at_specialization C.toPair hX hc).contDiffAt (n := 2)).restrict_scalars ℝ
  have h_loc_3952 : 0 < sum_100 (C.specialization_at_marked_point (X z) (c z)) := ((h_loc_12706 C.P (n + 1)).1 _).2.1.2 hB0.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (sum_100 (C.specialization_at_marked_point (X t) (c t)))) z :=
    (cont_diff_at_inner_product_bound h_loc_18732).log h_loc_3952.ne'
  have exh_100 : ContDiffAt ℝ 2 (fun w => Real.log (exists_bounded_radical_certificate w)) (X z) := twice_differentiable_log_value h_loc_21766
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (exists_bounded_radical_certificate (X t))) z := exh_100.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h_loc_21766)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have h_loc_21441 : (fun t => C.box_approximation_bound δ φ (X t) (c t)) = fun t =>
      (1 + δ) * Real.log (sum_100 (C.specialization_at_marked_point (X t) (c t))) -
        (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) * Real.log (exists_bounded_radical_certificate (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [h_loc_21441]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [h_loc_21441, block_diagonal_weight_relation h1 h2 h3]
    have e1 := C.left_integral_valuation_presentation.2.2 X c z hX hc hB
    have e2 : mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (X t))) z 1 = measurable_fiber_integral_sum (X z) (deriv X z) := by
      rw [show (fun t => Real.log (exists_bounded_radical_certificate (X t))) = (fun w => Real.log (exists_bounded_radical_certificate w)) ∘ X from rfl,
        hL.2.1 ℂ (Space_1 N) _ X z 1 exh_100 hX]
      exact (((h_loc_12706 N 0).2 (X z) h_loc_21766).2 _).1
    have spe_100 : mem_weight_subgroup_of_block_diagonal (fun t => φ (X t)) z 1 = mem_weight_subgroup_of_block_diagonal φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (Space_1 N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, spe_100]
    rfl

end w_arith.Hyperbolic_1.Log_1.HyperbolicDifferentiation_1
