module

public import P.ExistsBoundedCounterexampleCondition_M79179
import P.BoundedFiltration_M26432
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type}

theorem Loc.polynomial_subalgebra_restriction {Z : characteristic_locus → Γ} (h : Loc Z) : ∃ I, RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I :=
  h.imp fun _ => depends_on_iff_kernel_condition.1
theorem ker_le_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem ker_pair_eq_inf (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : Setoid.ker (exi_114 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem residue_bound_ker_eq {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I) : exists_uniform_residue_bound I (Setoid.ker Z) = H Z :=
  (entropy_eq_kernel_bound (depends_on_iff_kernel_condition.2 h)).symm
theorem smul_eq_move_of_eventual_residue_model (g : residue_coordinate_space) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : g • W.F x = W.F (x.move g.1) := W.configuration_map_equivariant g h

theorem eventual_residue_model_of_local {Z : characteristic_locus → Γ} (h : Loc Z) : (configuration_space.F (Setoid.ker Z)).EventualResidueModel := h.polynomial_subalgebra_restriction.imp fun _ => configuration_space.filtration_of_evaluation_condition
theorem smul_local_observable (g : residue_coordinate_space) {Z : characteristic_locus → Γ} (h : Loc Z) : g • witt_lift_matrix_condition W Z = witt_lift_matrix_condition W (prime_power_lift_condition_reindex g Z) := by
  rw [witt_lift_matrix_condition, witt_lift_matrix_condition, smul_eq_move_of_eventual_residue_model g (eventual_residue_model_of_local h), configuration_space.move_map, ker_reindex_eq_move]
theorem valuation_matrix_eq_of_same_fibers {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z Z') (h' : observable_relation Z' Z) : witt_lift_matrix_condition W Z = witt_lift_matrix_condition W Z' := by
  rw [witt_lift_matrix_condition, witt_lift_matrix_condition, le_antisymm (ker_le_of_observable_relation h') (ker_le_of_observable_relation h)]
theorem bounded_parameter_set_of_loc {Z : characteristic_locus → Γ} (h : Loc Z) : bou_100 Z (witt_lift_matrix_condition W Z) := fun g hg => by rw [smul_local_observable g h, hg]
theorem valuation_assignment_equivariant [Fintype Γ] : Eqv (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) := fun g _ hE => smul_local_observable g hE.1
theorem valuation_matrix_const (c : Γ) : witt_lift_matrix_condition W (fun _ => c) = 0 := by
  rw [witt_lift_matrix_condition, show Setoid.ker (fun _ : characteristic_locus => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.map_eq_zero_of_condition
private theorem norm_sq_eq_height {Z : characteristic_locus → Γ} (h : Loc Z) : (configuration_space.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.polynomial_subalgebra_restriction
  rw [(configuration_space.filtration_of_evaluation_condition hI).norm_sq_eq_self_pairing, (configuration_space.exists_pairing_realization hI le_rfl).2, residue_bound_ker_eq hI]
theorem valuation_measure_eq_gaussian {Z : characteristic_locus → Γ} (h : Loc Z) : (witt_lift_matrix_condition W Z).exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine Mri_100.mee_100 _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (configuration_space.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [witt_lift_matrix_condition, Fin_101.val_eq_ratio_multiplier, W.eventually_bounded_matrix_ratio (eventual_residue_model_of_local h), matrix_scale_bound, ← norm_sq_eq_height h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem local_value_sq_eq {Z : characteristic_locus → Γ} (h : Loc Z) : isi_100 (witt_lift_matrix_condition W Z) ^ 2 = H Z := by
  rw [witt_lift_matrix_condition, (W.eventual_residue_invariants (eventual_residue_model_of_local h)).2, norm_sq_eq_height h]
theorem pairing_eq_entropy_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.polynomial_subalgebra_restriction
  have chain := configuration_space.exists_pairing_realization hI (ker_le_of_observable_relation h')
  rw [witt_lift_matrix_condition, witt_lift_matrix_condition, W.pairing_eq_configuration_sum chain.1, chain.2, residue_bound_ker_eq (hI.trans (ker_le_of_observable_relation h'))]
theorem distance_sq_eq_height_sub {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ^ 2 = H Z - H Z' := by
  rw [dist_sq_eq_symm_integral, local_value_sq_eq h, local_value_sq_eq (h.smooth_curve_pair_function h'), pairing_eq_entropy_of_observable h h']
  ring
theorem prime_power_shift_estimate {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ √(H (exi_114 Z Z') - H Z') + √(H (exi_114 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.exi_114 h').polynomial_subalgebra_restriction
  have h₁ : RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I := hI.trans ((ker_pair_eq_inf Z Z').le.trans inf_le_left)
  have h₂ : RelationTerm.power_series_evaluation_condition (Setoid.ker Z') I := hI.trans ((ker_pair_eq_inf Z Z').le.trans inf_le_right)
  rw [← residue_bound_ker_eq hI, ← residue_bound_ker_eq h₁, ← residue_bound_ker_eq h₂, ker_pair_eq_inf]
  exact W.dist_le_sqrt_inf_gaps h₁ h₂
theorem independent_sum_and_orthogonality {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') :
    witt_lift_matrix_condition W (exi_114 Z Z') = witt_lift_matrix_condition W Z ⊞₂ witt_lift_matrix_condition W Z' ∧ matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = 0 := by
  have loc := h.1.exi_114 h.2.1
  obtain ⟨I, hI⟩ := loc.polynomial_subalgebra_restriction
  have h₁ : RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I := hI.trans ((ker_pair_eq_inf Z Z').le.trans inf_le_left)
  have h₂ : RelationTerm.power_series_evaluation_condition (Setoid.ker Z') I := hI.trans ((ker_pair_eq_inf Z Z').le.trans inf_le_right)
  have ske_100 : matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = 0 := by
    have sq : dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ^ 2 = _ := W.configuration_dist_sq h₁ h₂
      (.inr (.inr (by rw [← ker_pair_eq_inf, residue_bound_ker_eq hI, residue_bound_ker_eq h₁, residue_bound_ker_eq h₂, h.H])))
    rw [← ker_pair_eq_inf, residue_bound_ker_eq hI, residue_bound_ker_eq h₁, residue_bound_ker_eq h₂, h.H, dist_sq_eq_symm_integral, local_value_sq_eq h.1, local_value_sq_eq h.2.1] at sq
    linarith
  have sum : isi_100 (witt_lift_matrix_condition W Z ⊞₂ witt_lift_matrix_condition W Z') ^ 2 = H Z + H Z' := by
    rw [norm_add_sq_1, local_value_sq_eq h.1, local_value_sq_eq h.2.1, ske_100, mul_zero, add_zero]
  refine ⟨add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 ?_) ?_, ske_100⟩
  · rw [sum, local_value_sq_eq loc, h.H]
  · rw [sum, pairing_eq_entropy_of_observable loc fun _ _ e => congrArg Prod.fst e, pairing_eq_entropy_of_observable loc fun _ _ e => congrArg Prod.snd e]

theorem smul_preserves_invariants (g : residue_coordinate_space) (y : W.M.F) : (g • y).exists_computable_theta_level = y.exists_computable_theta_level ∧ (g • y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average :=
  ⟨Mri_100.filtration_map_level _ (W.ratio_multiplier_eq g Unit) (W.act.hom g).app_top y, W.projection_coloring_invariant g y⟩
theorem weighted_matrix_condition_smul (g : residue_coordinate_space) {n n' y : W.M.F} (h : Mri_100.weighted_witt_matrix_condition n n' y) : Mri_100.weighted_witt_matrix_condition (g • n) (g • n') (g • y) := fun a => by
  have ind : Mri_100.algebraic_independent_of_adjoin_eq_top ((g • y).step a) = g • Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a) :=
    (Mri_100.residual_map_apply _ (W.ratio_multiplier_eq g Unit) (W.act.hom g).app_top _).symm
  rw [Mri_100.filtration_pair_compatible_1, ind, bilinear_form_smul_invariant_1, bilinear_form_smul_invariant_1]
  exact h a
theorem compatible_pair_smul (g : residue_coordinate_space) {n n' : W.M.F} (h : Mri_100.compatible_ring_filtrations n n') : Mri_100.compatible_ring_filtrations (g • n) (g • n') := by
  rw [Mri_100.compatible_ring_filtrations, ← smul_box_add, h, pri_109]

end Ari_102.PrimeLocalAnalysis
