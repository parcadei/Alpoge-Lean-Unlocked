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
  h.imp fun _ => depends_on_iff_kernel_condition.mp

theorem ker_le_of_observable_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem ker_pair_eq_inf (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) :
    Setoid.ker (exi_114 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem residue_bound_ker_eq {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I) :
    exists_uniform_residue_bound I (Setoid.ker Z) = H Z := (entropy_eq_kernel_bound (depends_on_iff_kernel_condition.mpr h)).symm

theorem smul_eq_move_of_eventual_residue_model (g : residue_coordinate_space) {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : g • W.F x = W.F (x.move g.1) :=
  NormalizedMeasureAction.configuration_map_equivariant _ g h

theorem eventual_residue_model_of_local {Z : characteristic_locus → Γ} (h : Loc Z) : (configuration_space.F (Setoid.ker Z)).EventualResidueModel :=
  (Loc.polynomial_subalgebra_restriction h).imp fun _ => configuration_space.filtration_of_evaluation_condition

theorem smul_local_observable (g : residue_coordinate_space) {Z : characteristic_locus → Γ} (h : Loc Z) : g • witt_lift_matrix_condition W Z = witt_lift_matrix_condition W (prime_power_lift_condition_reindex g Z) := by
  rw [witt_lift_matrix_condition, witt_lift_matrix_condition, smul_eq_move_of_eventual_residue_model g (eventual_residue_model_of_local h), configuration_space.move_map, ker_reindex_eq_move]

theorem valuation_matrix_eq_of_same_fibers {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z Z') (h' : observable_relation Z' Z) :
    witt_lift_matrix_condition W Z = witt_lift_matrix_condition W Z' := by rw [witt_lift_matrix_condition, witt_lift_matrix_condition, le_antisymm (ker_le_of_observable_relation h') (ker_le_of_observable_relation h)]

theorem bounded_parameter_set_of_loc {Z : characteristic_locus → Γ} (h : Loc Z) : bou_100 Z (witt_lift_matrix_condition W Z) := fun g hg => by rw [smul_local_observable g h, hg]

theorem valuation_assignment_equivariant [Fintype Γ] : Eqv (witt_lift_matrix_condition W : (characteristic_locus → Γ) → W.M.F) := fun g _ hE => smul_local_observable g hE.1

theorem valuation_matrix_const (c : Γ) : witt_lift_matrix_condition W (fun _ => c) = 0 := by
  rw [witt_lift_matrix_condition, show Setoid.ker (fun _ : characteristic_locus => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.map_eq_zero_of_condition

theorem pairing_eq_entropy_of_observable {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.polynomial_subalgebra_restriction h
  obtain ⟨hc, hi⟩ := configuration_space.exists_pairing_realization hI (ker_le_of_observable_relation h')
  rw [witt_lift_matrix_condition, witt_lift_matrix_condition, W.pairing_eq_configuration_sum hc, hi, residue_bound_ker_eq (le_trans hI (ker_le_of_observable_relation h'))]

theorem local_value_sq_eq {Z : characteristic_locus → Γ} (h : Loc Z) : isi_100 (witt_lift_matrix_condition W Z) ^ 2 = H Z :=
  (MetricCone.pairing_self_eq_norm_sq _).symm.trans (pairing_eq_entropy_of_observable h fun _ _ e => e)

private theorem kernel_evaluation_conditions {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, RelationTerm.power_series_evaluation_condition (Setoid.ker Z) I ∧ RelationTerm.power_series_evaluation_condition (Setoid.ker Z') I ∧
      RelationTerm.power_series_evaluation_condition (Setoid.ker (exi_114 Z Z')) I :=
  (Loc.polynomial_subalgebra_restriction (h.exi_114 h')).imp fun _ hI =>
    ⟨le_trans hI (ker_le_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one Z Z')),
      le_trans hI (ker_le_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation Z Z')), hI⟩

theorem valuation_measure_eq_gaussian {Z : characteristic_locus → Γ} (h : Loc Z) :
    (witt_lift_matrix_condition W Z).exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine Mri_100.mee_100 _ fun a => ?_
  show _ = Fin_101.eta_100 _
  rw [← local_value_sq_eq (W := W) h, witt_lift_matrix_condition, (W.eventual_residue_invariants (eventual_residue_model_of_local h)).2, W.eventually_bounded_matrix_ratio (eventual_residue_model_of_local h), matrix_scale_bound,
    show {z : ℝ | a ≤ (configuration_space.F (Setoid.ker Z)).norm * z} =
      ((configuration_space.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem distance_sq_eq_height_sub {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : observable_relation Z' Z) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ^ 2 = H Z - H Z' := by
  have hip := pairing_eq_entropy_of_observable (W := W) h h'
  unfold MetricCone.matrix_family_bilinear_form at hip; rw [local_value_sq_eq h, local_value_sq_eq (h.smooth_curve_pair_function h')] at hip; linarith

theorem prime_power_shift_estimate {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ √(H (exi_114 Z Z') - H Z') + √(H (exi_114 Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := kernel_evaluation_conditions h h'
  have e := W.dist_le_sqrt_inf_gaps h₁ h₂
  rwa [← ker_pair_eq_inf, residue_bound_ker_eq h₁, residue_bound_ker_eq h₂, residue_bound_ker_eq h₃] at e

theorem independent_sum_and_orthogonality {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') :
    witt_lift_matrix_condition W (exi_114 Z Z') = witt_lift_matrix_condition W Z ⊞₂ witt_lift_matrix_condition W Z' ∧ matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = 0 := by
  have hp := h.1.exi_114 h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := kernel_evaluation_conditions h.1 h.2.1
  have hs := W.configuration_dist_sq h₁ h₂
  rw [← ker_pair_eq_inf, residue_bound_ker_eq h₁, residue_bound_ker_eq h₂, residue_bound_ker_eq h₃, h.H] at hs
  have h_loc_2977 : MetricCone.matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') = 0 := by
    unfold MetricCone.matrix_family_bilinear_form; rw [local_value_sq_eq h.1, local_value_sq_eq h.2.1, witt_lift_matrix_condition, witt_lift_matrix_condition, hs (Or.inr (Or.inr rfl))]; ring
  have hb := MetricCone.norm_add_sq_1 (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z')
  rw [h_loc_2977, local_value_sq_eq h.1, local_value_sq_eq h.2.1] at hb
  refine ⟨MetricCone.add_of_eventual_residue_model ((sq_le_sq₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _)).1
    (by rw [local_value_sq_eq hp, h.H, hb]; linarith)) ?_, h_loc_2977⟩
  rw [hb, pairing_eq_entropy_of_observable hp (FiniteMeasureModels.observable_relation_prime_power_zero_one Z Z'),
    pairing_eq_entropy_of_observable hp (FiniteMeasureModels.coordinate_pair_relation Z Z')]
  linarith

theorem smul_preserves_invariants (g : residue_coordinate_space) (y : W.M.F) : (g • y).exists_computable_theta_level = y.exists_computable_theta_level ∧ (g • y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average :=
  ⟨Fin_101.map_preserves_theta_level _ (W.ratio_multiplier_eq g Unit) y, W.projection_coloring_invariant g y⟩

theorem weighted_matrix_condition_smul (g : residue_coordinate_space) {n n' y : W.M.F} (h : Mri_100.weighted_witt_matrix_condition n n' y) :
    Mri_100.weighted_witt_matrix_condition (g • n) (g • n') (g • y) := fun a => by
  have e : g • Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a) = Mri_100.algebraic_independent_of_adjoin_eq_top ((g • y).step a) :=
    (Mri_100.residual_map_apply _ _ _ _ : Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit) (Mri_100.algebraic_independent_of_adjoin_eq_top (y.step a)) = _)
  have matrix_family_bilinear_form : ∀ x z : W.M.F, MetricCone.matrix_family_bilinear_form (g • x) (g • z) = MetricCone.matrix_family_bilinear_form x z := W.pairing_permutation_invariant g
  simpa only [Mri_100.filtration_pair_compatible_1, ← e, matrix_family_bilinear_form] using h a

theorem compatible_pair_smul (g : residue_coordinate_space) {n n' : W.M.F} (h : Mri_100.compatible_ring_filtrations n n') : Mri_100.compatible_ring_filtrations (g • n) (g • n') :=
  Fin_101.compatible_pair_map_iff _ (W.ratio_multiplier_eq g Unit) h

end Ari_102.PrimeLocalAnalysis
