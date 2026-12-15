import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace cut_out_in_weight_of_reduction

open Filter Topology Metric
open scoped ContDiff

def con_101 (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def lifted_constraint_subspace (w : ℂ) : ℂ := -((con_101 w : ℂ) * w⁻¹)

lemma power_series_lift_eq_zero {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : con_101 w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma lattice_valuation_relation_of_depth_bound {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : con_101 w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma cont_diff_cutoff : ContDiff ℝ ∞ con_101 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma cont_diff_lifted_constraint : ContDiff ℝ ∞ lifted_constraint_subspace := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have exi_115 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] lifted_constraint_subspace := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [lifted_constraint_subspace, power_series_lift_eq_zero hu]
    exact contDiffAt_const.congr_of_eventuallyEq exi_115.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (con_101 u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp cont_diff_cutoff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma cont_diff_scaled_kernel (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • lifted_constraint_subspace (ε⁻¹ • z)) :=
  (cont_diff_lifted_constraint.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma mul_kernel_eq_complement (w : ℂ) : 1 + w * lifted_constraint_subspace w = ((1 - con_101 w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : con_101 0 = 0 := power_series_lift_eq_zero (by simp)
    simp [lifted_constraint_subspace, this]
  · simp only [lifted_constraint_subspace]
    have : w * -((con_101 w : ℂ) * w⁻¹) = -(con_101 w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma directional_derivative_eq_zero_2 {w : ℂ} (hw : 1 / 2 < ‖w‖) : Hyperbolic_1.directional_derivative lifted_constraint_subspace w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have exi_115 : lifted_constraint_subspace =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [lifted_constraint_subspace, lattice_valuation_relation_of_depth_bound (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [Hyperbolic_1.directional_derivative, exi_115.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma exists_directional_derivative_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖Hyperbolic_1.directional_derivative lifted_constraint_subspace w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ lifted_constraint_subspace w :=
    cont_diff_lifted_constraint.continuous_fderiv (by simp)
  have hg : Continuous fun w => Hyperbolic_1.directional_derivative lifted_constraint_subspace w 1 := by
    unfold Hyperbolic_1.directional_derivative
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [directional_derivative_eq_zero_2 (by linarith)]; simp

end cut_out_in_weight_of_reduction

theorem cut_out_in_weight_of_reduction : cut_out_in_weight_of_norm_mean := by
  intro _
  obtain ⟨B, hB0, hB⟩ := bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.exists_directional_derivative_bound
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.cont_diff_scaled_kernel ε
  have key : 1 + z * (ε⁻¹ • bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z))
      = ((1 - bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.con_101 (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.mul_kernel_eq_complement]
  have hm := (bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.cont_diff_lifted_constraint.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : Hyperbolic_1.directional_derivative (fun z => ε⁻¹ • bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • Hyperbolic_1.directional_derivative bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z) 1 := by
    rw [Hyperbolic_1.directional_derivative, Hyperbolic_1.directional_derivative, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.con_101]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖Hyperbolic_1.directional_derivative bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lifted_constraint_subspace (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, bombieri_lang_height_hypothesis.cut_out_in_weight_of_reduction.lattice_valuation_relation_of_depth_bound]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
