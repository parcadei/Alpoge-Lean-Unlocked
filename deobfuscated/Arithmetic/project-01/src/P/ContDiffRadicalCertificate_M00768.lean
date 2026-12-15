import P.SecondFormAdd_M23494

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.AnalyticDerivative_1

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.LocalMinimumDerivatives

variable {n : ℕ}

theorem cont_diff_radical_certificate : ContDiff ℝ ∞ (fun v : Space_1 n => exists_bounded_radical_certificate v) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem analytic_weight_of_continuous_on {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ} (h_mem_2487 : IsOpen Ω)
    (hw : ContinuousOn w Ω) : analytic_weight_condition_2 Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (h_mem_2487.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem admissible_weight_of_nonneg (hP : analytic_derivative_condition_16) {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ} (h_mem_2487 : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (h_loc_1296 : ∀ y ∈ Ω, ∀ u, 0 ≤ mem_weight_subgroup_of_block_diagonal w y u) : admissible_weight_1 Ω w := by
  refine (hP n Ω w h_mem_2487 (analytic_weight_of_continuous_on h_mem_2487 hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (h_mem_2487.mem_nhds hy)).of_le (by simp)
  exact (h_loc_1296 y hy u).trans (levi_form_le_of_local_max hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem levi_form_norm_sq_sub (hL : matrix_analyticity_hypothesis) (y x u : Space_1 n) : mem_weight_subgroup_of_block_diagonal (fun z => exists_bounded_radical_certificate (z - y)) x u = exists_bounded_radical_certificate u := by
  have h := hL.2.1 (Space_1 n) (Space_1 n) exists_bounded_radical_certificate (fun z => z - y) x u
    ((cont_diff_radical_certificate (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : Space_1 n => z - y) x = ContinuousLinearMap.id ℂ (Space_1 n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem hermitian_cauchy_schwarz (x u : Space_1 n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ exists_bounded_radical_certificate x * exists_bounded_radical_certificate u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ exists_bounded_radical_certificate x * exists_bounded_radical_certificate u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [exists_bounded_radical_certificate] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem levi_form_log_norm_sq_add_nonneg (hL : matrix_analyticity_hypothesis) {ε : ℝ} (hε : 0 < ε) (x u : Space_1 n) :
    0 ≤ mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate z + ε ^ 2)) x u := by
  have hN : 0 ≤ exists_bounded_radical_certificate x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < exists_bounded_radical_certificate x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (exists_bounded_radical_certificate x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (exists_bounded_radical_certificate x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (Space_1 n) (fun t : ℝ => Real.log (t + ε ^ 2)) exists_bounded_radical_certificate x u
    ((cont_diff_radical_certificate (n := n)).contDiffAt.of_le (by simp)) hχ
  have exists_normalized_moment_derivative : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have has_deriv_at_linear_mul_difference : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (exists_bounded_radical_certificate x) = -((exists_bounded_radical_certificate x + ε ^ 2) ^ 2)⁻¹ := by
    rw [exists_normalized_moment_derivative, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (exists_bounded_radical_certificate z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ exists_bounded_radical_certificate from rfl, h,
    has_deriv_at_linear_mul_difference, exists_normalized_moment_derivative, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := hermitian_cauchy_schwarz x u
  have hu : 0 ≤ exists_bounded_radical_certificate u := Finset.sum_nonneg fun i _ => by positivity
  have key : exists_bounded_radical_certificate x * exists_bounded_radical_certificate u ≤ (exists_bounded_radical_certificate x + ε ^ 2) * exists_bounded_radical_certificate u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((exists_bounded_radical_certificate x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((exists_bounded_radical_certificate x + ε ^ 2) ^ 2)⁻¹ * ((exists_bounded_radical_certificate x + ε ^ 2) * exists_bounded_radical_certificate u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (exists_bounded_radical_certificate x + ε ^ 2)⁻¹ * exists_bounded_radical_certificate u := by field_simp

theorem directional_form_congr {f₁ f₂ : Space_1 n → ℝ} {y : Space_1 n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal f₁ y u = mem_weight_subgroup_of_block_diagonal f₂ y u := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

private def complex_line_embedding : ℂ →L[ℂ] Space_1 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem log_norm_sq_mixed_derivative_zero (hL : matrix_analyticity_hypothesis) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    mem_weight_subgroup_of_block_diagonal (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := complex_line_embedding
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = exists_bounded_radical_certificate ∘ ι := by
    funext z
    simp [exists_bounded_radical_certificate, ι, complex_line_embedding]
  have h_loc_1296 : mem_weight_subgroup_of_block_diagonal (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (Space_1 1) exists_bounded_radical_certificate ι w c ((cont_diff_radical_certificate (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [exists_bounded_radical_certificate, ι, complex_line_embedding]
  have hG : Differentiable ℝ (fun p : Space_1 1 => (exists_bounded_radical_certificate p : ℂ)) :=
    (ofRealCLM.contDiff.comp (cont_diff_radical_certificate (n := 1))).differentiable (by simp)
  have h_loc_11417 : exists_real_invertible_intertwiner (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : Space_1 1 => (exists_bounded_radical_certificate p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [exists_bounded_radical_certificate, ι, complex_line_embedding]
    unfold exists_real_invertible_intertwiner
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have com_102 : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, complex_line_embedding, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, h_loc_1296]
  rw [h_loc_11417, com_102, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem holomorphic_weight_estimate (hL : matrix_analyticity_hypothesis) (hH : analytic_map_measure_condition) (hP : analytic_derivative_condition_16) {Ω : Set (Space_1 n)}
    (h_mem_2487 : IsOpen Ω) {h : Space_1 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : Space_1 n → ℝ}
    (wed_100 : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, mem_weight_subgroup_of_block_diagonal v x u ≤ Λ * exists_bounded_radical_certificate u) (y : Space_1 n) :
    admissible_weight_1 Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * exists_bounded_radical_certificate (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω h_mem_2487).1 h hh).1
  have h_loc_3445 : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have h_loc_16538 : ContDiff ℝ ∞ (fun z : Space_1 n => exists_bounded_radical_certificate (z - y)) := cont_diff_radical_certificate.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * exists_bounded_radical_certificate (z - y)) Ω :=
    wed_100.neg.add (contDiffOn_const.mul h_loc_16538.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * exists_bounded_radical_certificate (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn h_loc_3445).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine admissible_weight_of_nonneg hP h_mem_2487 hW fun z hz u => ?_
  have hme_111 : Ω ∈ 𝓝 z := h_mem_2487.mem_nhds hz
  have h_loc_23649 : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * exists_bounded_radical_certificate (z - y))) z :=
    (hW.contDiffAt hme_111).of_le (by simp)
  by_cases h0 : h z = 0
  · refine second_variation_nonneg_of_local_min h_loc_23649 (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : Space_1 n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : Space_1 n → ℝ := fun x => (-1) * v x
    set f₃ : Space_1 n → ℝ := fun x => Λ * exists_bounded_radical_certificate (x - y)
    have h_loc_20866 : ContDiffAt ℝ 2 h z := (h_loc_3445.contDiffAt hme_111).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have h_loc_5242 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := h_loc_5242.comp z h_loc_20866
    have h_loc_12225 : ContDiffAt ℝ 2 v z := (wed_100.contDiffAt hme_111).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul h_loc_12225
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (h_loc_16538.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * exists_bounded_radical_certificate (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [directional_form_congr heq u, hL.2.2.1 (Space_1 n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, second_form_add (g := f₂ + f₃) h₁ (h₂.add h₃), second_form_add h₂ h₃]
    have l₁ : mem_weight_subgroup_of_block_diagonal f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (Space_1 n) ℂ _ h z u h_loc_5242 (han z hz), log_norm_sq_mixed_derivative_zero hL h0]
    have l₂ : mem_weight_subgroup_of_block_diagonal f₂ z u = -mem_weight_subgroup_of_block_diagonal v z u := by
      rw [second_form_const_mul h_loc_12225]; ring
    have l₃ : mem_weight_subgroup_of_block_diagonal f₃ z u = Λ * exists_bounded_radical_certificate u := by
      rw [second_form_const_mul (h_loc_16538.contDiffAt.of_le (by simp)), levi_form_norm_sq_sub hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-mem_weight_subgroup_of_block_diagonal v z u + Λ * exists_bounded_radical_certificate u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖exists_real_invertible_intertwiner (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end w_arith.Hyperbolic_1.DifferentialIntegration.ambient_condition.AnalyticDerivative_1
