module
public import P.ExistsUniformLocalConstant_M92711
public import P.FiniteFiberMapEqModification_M81457
public import P.SubmodulePreorder_M44948
public import P.StepMeasureBound_M37589

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem square_corner_bounds_smul_4 {C : ℝ≥0} (analytic_geometry : C ≠ 0) {x y : M.F} {e : lattice_automorphism_subgroup (M.Sub Unit)} {c : ℝ}
    (h : Ari_102.Pri_101.SquareCornerBounds x (e • C⁻¹ • y) c) : Ari_102.Pri_101.SquareCornerBounds (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast analytic_geometry
  have h_loc_17455 : C⁻¹ ≠ 0 := inv_ne_zero analytic_geometry
  unfold Ari_102.Pri_101.SquareCornerBounds at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [Mri_100.smul_step_bounds analytic_geometry, lattice_automorphism_subgroup.smul_step_bounds]
    rw [lattice_automorphism_subgroup.smul_step_bounds, Mri_100.smul_step_bounds h_loc_17455] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [Mri_100.smul_step_bounds analytic_geometry, lattice_automorphism_subgroup.smul_step_bounds]
    rw [lattice_automorphism_subgroup.smul_step_bounds, Mri_100.smul_step_bounds h_loc_17455] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have spe_100 : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [spe_100]
    exact h2

theorem transformed_unit_pow (D : ℕ) (s : (padic_matrix_set_transform p)ˣ) :
    ((ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).apply_symm_apply (s : padic_matrix_set_transform p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem projective_residue_estimate {w : M.F} (hn : isi_100 (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)) = isi_100 w)
    (height_linear_forms_le : matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ N.up) (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)) = matrix_family_bilinear_form N.up w)
    (hdn : matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ N.exi_145) (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)) = matrix_family_bilinear_form N.exi_145 w) :
    TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)) = -matrix_family_bilinear_form N.exi_145 w ∧
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)) = -matrix_family_bilinear_form N.up w ∧
      (linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)).coefficient_bound_of_algebraic_independence ≤ -matrix_family_bilinear_form N.up w - matrix_family_bilinear_form N.exi_145 w := by
  set h := linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145) with hh
  have H := transcendental_submodule_condition p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145)
  rw [← hh] at H
  have hei_103 : ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ≠ ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by simp
  have h_loc_20358 : ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_integrable_63 : ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_loc_8599 : N.up ⊞₂ N.exi_145 = 0 := N.adj_100
  have h_loc_339 : N.exi_145 ⊞₂ N.up = 0 := N.adj_100.symm
  have u0 := TranscendentalParameter.estimate_add_limit_le_translate (ξ := h) (s := ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (z := N.up) (z' := N.exi_145)
  rw [h_loc_8599, TranscendentalParameter.estimate_zero, hdn] at u0
  have small_range_measure_transfer := TranscendentalParameter.estimate_add_limit_le_translate (ξ := h) (s := OnePoint.infty) (z := N.exi_145) (z' := N.up)
  rw [h_loc_339, TranscendentalParameter.estimate_zero, height_linear_forms_le] at small_range_measure_transfer
  have analytic_at_of_local_condition := marked_fiber_dichotomy_of_val_le_two p h_loc_20358 N.up 0 H.fin
  rw [TranscendentalParameter.estimate_zero, box_zero_eq_top, matrix_family_pairing_comm, height_linear_forms_le] at analytic_at_of_local_condition
  have li := marked_fiber_dichotomy_of_val_le_two p h_loc_20358 0 N.exi_145 H.fin
  rw [TranscendentalParameter.estimate_zero, zero_box_add_1, matrix_family_pairing_comm, hdn] at li
  have c1 := TranscendentalParameter.depth_weight_le_pairing (ξ := h) (s := ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (z := w)
  have c2 := (le_abs_self _).trans (abs_bilinear_form_le_1 w (h.exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))))
  rw [TranscendentalParameter.integrality_invariant_under_modification_1, hn] at c2
  have hE := H.eq
  have hsum : TranscendentalParameter.PolynomialGrowthFiltration (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up w N.exi_145) h =
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up h + TranscendentalParameter.estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) w h +
        TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 h - h.coefficient_bound_of_algebraic_independence := by
    classical
    unfold TranscendentalParameter.PolynomialGrowthFiltration Ari_102.Pri_101.projective_residue_finset
    rw [Finset.sum_insert (by simp [hei_103, h_loc_20358]), Finset.sum_insert (by simp [h_integrable_63]), Finset.sum_singleton]
    simp [Ari_102.Pri_101.theta_triple_profile, hei_103.symm, h_loc_20358.symm, h_integrable_63.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : isi_100 w ^ 2 = isi_100 w * isi_100 w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem bounded_steps_approximation (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) (h_le_634 : N.up.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_loc_1758 : N.exi_145.mul_volume_ball_le_lintegral_of_circle_average = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.local_approximation_bound p D c y) :
    ∃ ξ : scalar_extension_condition_1 p M, ξ.transcendental_parameter_condition ∧
      (∃ K : ℝ, ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → ∀ D : ℕ,
        Ari_102.Pri_101.SquareCornerBounds (ξ.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
          (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up ξ = -matrix_family_bilinear_form N.exi_145 y ∧
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 ξ = -matrix_family_bilinear_form N.up y ∧
      ξ.coefficient_bound_of_algebraic_independence ≤ -matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y := by
  obtain ⟨C, h_lt_213, h_loc_19040⟩ := exists_uniform_local_constant measure_singleton_zero htop hbot hfp
  have analytic_geometry : C ≠ 0 := h_lt_213.ne'
  have h_loc_1261 : (C : ℝ) ≠ 0 := by exact_mod_cast analytic_geometry
  set h := linear_relation_space p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145) with hh
  have hlo_133 : ∀ s : OnePoint (padic_matrix_set_transform p), h.exi_113 s = level_point_action N (C⁻¹ • y) s := fun s =>
    finite_fiber_map_eq_modification p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145) s
  have h_loc_6109 : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → ∀ D : ℕ,
      Ari_102.Pri_101.SquareCornerBounds (h.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
        (unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := h_loc_19040 D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s) (by rw [transformed_unit_pow]; exact hs)
    rw [transformed_unit_pow] at h1
    rw [hlo_133]
    exact h1
  obtain ⟨hn, height_linear_forms_le, hdn⟩ := bounded_finset_prod_of_bounded.step_measure_bound measure_singleton_zero h_le_634 h_loc_1758 htop hbot h_lt_213 h_loc_6109
  obtain ⟨com_109, coordinate_evaluation_condition, mul_ad_eq_zero_of_weights⟩ := projective_residue_estimate hn height_linear_forms_le hdn
  have H := transcendental_submodule_condition p (Ari_102.Pri_101.projective_residue_finset p) (Ari_102.Pri_101.theta_triple_profile N.up (C⁻¹ • y) N.exi_145)
  rw [← hh] at H
  have hiu : matrix_family_bilinear_form N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * matrix_family_bilinear_form N.up y := matrix_family_bilinear_form_smul_right _ _ _
  have local_valuation_transfer_of_variable_family : matrix_family_bilinear_form N.exi_145 (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * matrix_family_bilinear_form N.exi_145 y := matrix_family_bilinear_form_smul_right _ _ _
  rw [NNReal.coe_inv] at hiu local_valuation_transfer_of_variable_family
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [TranscendentalParameter.polynomial_criterion_smul]
    have h2 := square_corner_bounds_smul_4 analytic_geometry (h_loc_6109 s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [TranscendentalParameter.single_depth_weight_smul, com_109, local_valuation_transfer_of_variable_family]
    field_simp
  · rw [TranscendentalParameter.single_depth_weight_smul, coordinate_evaluation_condition, hiu]
    field_simp
  · have con_105 : (C • h).coefficient_bound_of_algebraic_independence = C * h.coefficient_bound_of_algebraic_independence := by
      unfold TranscendentalParameter.coefficient_bound_of_algebraic_independence
      rw [TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [con_105]
    have integral_finset : (0 : ℝ) ≤ C := C.2
    have e : -matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y = C * ((C : ℝ)⁻¹ * -matrix_family_bilinear_form N.up y - (C : ℝ)⁻¹ * matrix_family_bilinear_form N.exi_145 y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ integral_finset
    rw [hiu, local_valuation_transfer_of_variable_family] at mul_ad_eq_zero_of_weights
    linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2
