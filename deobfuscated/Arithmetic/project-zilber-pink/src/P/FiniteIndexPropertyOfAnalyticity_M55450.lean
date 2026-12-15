import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma matrix_analytic_on_const_1 {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : matrix_analytic_on ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma directional_derivative_const {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : matrix_directional_derivative ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [matrix_directional_derivative]

private lemma directional_derivative_neg_1 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrix_directional_derivative ℝ f z (-v) = -matrix_directional_derivative ℝ f z v := by
  ext i j
  simp [matrix_directional_derivative]

private lemma directional_derivative_neg {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrix_directional_derivative ℝ (fun y => -f y) z v = -matrix_directional_derivative ℝ f z v := by
  ext i j
  simp [matrix_directional_derivative, Matrix.neg_apply, fderiv_fun_neg]

private lemma directional_derivative_trace {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : matrix_analytic_on ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (matrix_directional_derivative ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [matrix_directional_derivative]

private lemma pos_def_congruence_1 {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma directional_derivative_congruence {p r : Type} [Fintype p] (dedekind_valuation : dedekind_valuation_condition_1) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrix_analytic_on ℝ H {z}) : matrix_analytic_on ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, matrix_directional_derivative ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * matrix_directional_derivative ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := dedekind_valuation ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (matrix_analytic_on_const_1 _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (matrix_analytic_on_const_1 _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, directional_derivative_const, directional_derivative_const]
  simp

private lemma compressed_matrix_derivative_formula {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (dedekind_valuation : dedekind_valuation_condition_1) (double_le_scaled_pow : matrix_inv_and_det_derivative_formulas) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrix_analytic_on ℝ H {z}) (dif_105 : (Bᵀ * H z * B).det ≠ 0) :
    matrix_analytic_on ℝ (fun y => proj_comp_smul_add (H y) B) {z} ∧ ∀ v, matrix_directional_derivative ℝ (fun y => proj_comp_smul_add (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * matrix_directional_derivative ℝ H z v * (1 - proj_comp_smul_add (H z) B) := by
  obtain ⟨h1, -, h3⟩ := dedekind_valuation ℝ ℂ {z}
  obtain ⟨aG, bounded_relation_complexity_comp⟩ := directional_derivative_congruence dedekind_valuation B hH
  have h_loc_7762 : matrix_analytic_on ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact dif_105
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (matrix_analytic_on_const_1 _ _) h_loc_7762
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (matrix_analytic_on_const_1 _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have h_loc_18157 := (double_le_scaled_pow ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG dif_105).1
  show matrix_directional_derivative ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    directional_derivative_const, directional_derivative_const, h_loc_18157, bounded_relation_complexity_comp]
  simp only [proj_comp_smul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma positive_matrix_compression_estimate {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (dedekind_valuation : dedekind_valuation_condition_1) (double_le_scaled_pow : matrix_inv_and_det_derivative_formulas) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrix_analytic_on ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrix_directional_derivative ℝ H z w = H z * matrix_directional_derivative ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => matrix_pair_invariant (H u) B) z w = (proj_comp_smul_add (H z) B * matrix_directional_derivative ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := dedekind_valuation ℝ ℂ {z}
  obtain ⟨aG, bounded_relation_complexity_comp⟩ := directional_derivative_congruence dedekind_valuation B hH
  have h_loc_9470 := (pos_def_congruence_1 B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have exh_100 := (hdiff.hasFDerivAt.log h_loc_9470.ne').fderiv
  simp only [matrix_pair_invariant]
  rw [exh_100, FunLike.coe_smul, Pi.smul_apply, (double_le_scaled_pow ℝ ℂ r _ z w aG h_loc_9470.ne').2, bounded_relation_complexity_comp, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h_loc_9470.ne', one_mul]
  set A := matrix_directional_derivative ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [proj_comp_smul_add, Matrix.mul_assoc]

private lemma positive_matrix_variation_formula {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (dedekind_valuation : dedekind_valuation_condition_1) (double_le_scaled_pow : matrix_inv_and_det_derivative_formulas) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrix_analytic_on ℝ H {z}) (hK : matrix_analytic_on ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrix_directional_derivative ℝ H z w = H z * matrix_directional_derivative ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (proj_comp_smul_add (H u) B * matrix_directional_derivative ℝ K u (I * w)).trace) z w =
      (proj_comp_smul_add (H z) B * matrix_directional_derivative ℝ K z (I * w) * (1 - proj_comp_smul_add (H z) B) * matrix_directional_derivative ℝ K z (I * w)).trace +
      (proj_comp_smul_add (H z) B * matrix_directional_derivative ℝ (fun u => matrix_directional_derivative ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := dedekind_valuation ℝ ℂ {z}
  have dif_105 := (pos_def_congruence_1 B hpos hB).det_pos.ne'
  obtain ⟨relation_witness_weight, bounded_bilinear_relation_complexity⟩ := compressed_matrix_derivative_formula dedekind_valuation double_le_scaled_pow B hH dif_105
  have bound_mono_left := (h2 p p K hK (I * w)).1
  obtain ⟨scaled_different_family, h_loc_865⟩ := h1 p p p _ _ relation_witness_weight bound_mono_left
  rw [directional_derivative_trace scaled_different_family, h_loc_865 z (Set.mem_singleton z), bounded_bilinear_relation_complexity, hHK, Matrix.trace_add]
  congr 1
  simp only [proj_comp_smul_add, Matrix.mul_assoc]

private lemma positive_matrix_derivative_symmetric {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (matrix_directional_derivative ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [matrix_directional_derivative, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem finite_index_property_of_analyticity : coordinate_field_of_extension_hypotheses := by
  intro dedekind_valuation double_le_scaled_pow h_arg_3955 p r _ _ _ _ H K B u0 hH hK exi_115 hB
  have eval_mv_power_series : ∀ {F : ℂ → Matrix p p ℝ}, matrix_analytic_on ℝ F {u0} → ∀ᶠ u in 𝓝 u0, matrix_analytic_on ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have h_loc_15145 := (eval_mv_power_series hH).and exi_115
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => matrix_pair_invariant (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (proj_comp_smul_add (H u) B * matrix_directional_derivative ℝ K u (I * w)).trace := fun w =>
    h_loc_15145.mono fun u hu => positive_matrix_compression_estimate dedekind_valuation double_le_scaled_pow B hu.1 hu.2.1 hu.2.2 hB w
  have h_loc_17620 : (H u0).PosDef := exi_115.self_of_nhds.1
  have h_loc_20282 := exi_115.self_of_nhds.2
  have h_loc_2874 : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => matrix_pair_invariant (H u) B) z w) u0 w =
      (proj_comp_smul_add (H u0) B * matrix_directional_derivative ℝ K u0 (I * w) * (1 - proj_comp_smul_add (H u0) B) * matrix_directional_derivative ℝ K u0 (I * w)).trace +
      (proj_comp_smul_add (H u0) B * matrix_directional_derivative ℝ (fun u => matrix_directional_derivative ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, positive_matrix_variation_formula dedekind_valuation double_le_scaled_pow B hH hK h_loc_17620 h_loc_20282 hB w]
  have h_loc_6512 : matrix_directional_derivative ℝ (fun u => matrix_directional_derivative ℝ K u (I * I)) u0 I = -matrix_directional_derivative ℝ (fun u => matrix_directional_derivative ℝ K u (I * 1)) u0 1 := by
    have h2 := ((dedekind_valuation ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, directional_derivative_neg_1]
    rw [directional_derivative_neg, h2]
  have hsym : ∀ w, (H u0 * matrix_directional_derivative ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← h_loc_20282 w]
    exact positive_matrix_derivative_symmetric (exi_115.mono fun u hu => hu.1) w
  obtain ⟨h_mem_1528, -⟩ := h_arg_3955 p r (H u0) _ B h_loc_17620 (hsym 1) hB
  obtain ⟨h_diff, int_109⟩ := h_arg_3955 p r (H u0) _ B h_loc_17620 (hsym I) hB
  have h_loc_23120 : etale_solution_det (fun u => matrix_pair_invariant (H u) B) u0 =
      (proj_comp_smul_add (H u0) B * matrix_directional_derivative ℝ K u0 (I * 1) * (1 - proj_comp_smul_add (H u0) B) * matrix_directional_derivative ℝ K u0 (I * 1)).trace +
      (proj_comp_smul_add (H u0) B * matrix_directional_derivative ℝ K u0 (I * I) * (1 - proj_comp_smul_add (H u0) B) * matrix_directional_derivative ℝ K u0 (I * I)).trace := by
    simp only [etale_solution_det]
    rw [h_loc_2874 1, h_loc_2874 I, h_loc_6512, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨h_loc_23120 ▸ add_nonneg h_mem_1528 h_diff, fun h0 => ?_⟩
  rw [h_loc_23120] at h0
  obtain ⟨C, hC⟩ := int_109 (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, directional_derivative_neg_1, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end SiegelGeometry.holds_for_admissible_forms
