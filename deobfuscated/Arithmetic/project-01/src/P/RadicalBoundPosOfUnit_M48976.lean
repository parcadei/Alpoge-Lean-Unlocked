import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticTaylorSeries_1

open w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma block_diagonal_weight_add {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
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

theorem analytic_matrix_estimate (hL : matrix_analyticity_hypothesis) (h_loc_12706 : PrimeFamilyEstimates) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) (X : ℂ → Space_1 N) (B : ℂ → Fin (n + 1) → Space_1 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hF : ∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (B t)) :
    ContDiffAt ℝ 2 (fun t => box_approximation_bound δ φ (X t) (B t)) z ∧
      mem_weight_subgroup_of_block_diagonal (fun t => box_approximation_bound δ φ (X t) (B t)) z 1 = C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z) := by
  have hF0 := hF.self_of_nhds
  have h_loc_21766 : X z ≠ 0 := hF0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_loc_22355 : ContDiffAt ℝ 2 B z := (hB.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_loc_3952 : 0 < sum_100 (B z) := ((h_loc_12706 N (n + 1)).1 (B z)).2.1.2 hF0.2.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (sum_100 (B t))) z := (cont_diff_at_inner_product_bound h_loc_22355).log h_loc_3952.ne'
  have exh_100 : ContDiffAt ℝ 2 (fun w => Real.log (exists_bounded_radical_certificate w)) (X z) := twice_differentiable_log_value h_loc_21766
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (exists_bounded_radical_certificate (X t))) z := exh_100.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h_loc_21766)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have h_loc_21441 : (fun t => box_approximation_bound δ φ (X t) (B t)) = fun t =>
      (1 + δ) * Real.log (sum_100 (B t)) - ((n : ℝ) + 1 - δ) * Real.log (exists_bounded_radical_certificate (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [h_loc_21441]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [h_loc_21441, block_diagonal_weight_add h1 h2 h3]
    have e1 := C.left_integral_valuation_presentation.2.2 X B z hX hB hF
    have e2 : mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (X t))) z 1 = measurable_fiber_integral_sum (X z) (deriv X z) := by
      rw [show (fun t => Real.log (exists_bounded_radical_certificate (X t))) = (fun w => Real.log (exists_bounded_radical_certificate w)) ∘ X from rfl,
        hL.2.1 ℂ (Space_1 N) _ X z 1 exh_100 hX]
      exact (((h_loc_12706 N 0).2 (X z) h_loc_21766).2 _).1
    have spe_100 : mem_weight_subgroup_of_block_diagonal (fun t => φ (X t)) z 1 = mem_weight_subgroup_of_block_diagonal φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (Space_1 N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, spe_100]
    rfl

end w_arith.Hyperbolic_1.AnalyticTaylorSeries_1
