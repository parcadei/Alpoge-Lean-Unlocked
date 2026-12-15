module
public import P.ThetaFunctionalEq_M21999
import P.EventuallyTransferToAlgClosedFields_M35907
import P.CompleteFiltrationOfLocalConstancy_M96634

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem measure_coordinate_inf (C : M.DescendingFiltration) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    Fin_101.eta_100 (C.filtration_subspace_map Unit S ⊓ C.filtration_subspace_map Unit T) = Fin_101.eta_100 (S ⊓ T) := by
  refine Eq.trans ?_ (C.siegel_value_le_of_polynomial_map.rank_transport_eq Unit (S ⊓ T))
  show _ = Fin_101.eta_100 (C.filtration_subspace_map Unit (S ⊓ T))
  rw [← inf_idem (C.filtration_subspace_map Unit (S ⊓ T)), C.filtration_inf_compatibility, C.filtration_inf_compatibility]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, Fin_101.interval_subspace_map_inf_1 _ (by rwa [int_102.Sub.pow_unit_1])]
  have z : ∀ U ≤ T, Fin_101.interval_subspace_map (C.witt_level_representation_bound j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((Fin_101.interval_subspace_map_le_iff_1 _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [int_102.Sub.pow_unit_1]; exact hU.trans l)))).trans (Fin_101.interval_map_bot _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem pairing_filtration_map (C : M.DescendingFiltration) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = matrix_family_bilinear_form x y := by
  rw [Mri_100.independent_sum_matrix_estimate, Mri_100.independent_sum_matrix_estimate, Mri_100.joint_measure_eq_of_upper_rectangles (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) (μ := x.theta_add_two_smul y) fun a b => by
    rw [Mri_100.measure_upper_rectangle_eq_inf]; exact (measure_coordinate_inf C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v)
include hm wed_100
theorem jacobian_det_projection_bound (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => z ⊞₂ y i) β ≤ differentiable_at_jacobian_det v y β + Fintype.card ρ * z.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, ← MatrixMeasure_3.projection_coloring_replicate, add_comm, ← Mri_100.filtration_sum_projection]
  exact Mri_100.projection_coloring_mono (MatrixMeasure_3.weighted_vector_step wed_100 z y β)
theorem jacobian_bound_map_le {M' : Fin_101.{u} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) β ≤ differentiable_at_jacobian_det v y β := by
  refine integral_mono (integrable_weighted_coordinates (d.paired_integrals_eq_diagonal.trans hm) wed_100 _ β) (integrable_weighted_coordinates hm wed_100 y β) fun b => ?_
  simp only [weighted_matrix_bound_1, Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]
  exact sub_le_sub_right (MatrixMeasure_3.matrix_subspace_measure_lower_bound d _) _
private theorem jacobian_bound_add_common {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β ≤ differentiable_at_jacobian_det v y β := by
  simpa only [Mri_100.residue_weight_eq_succ, hz, mul_zero, add_zero] using jacobian_det_projection_bound hm wed_100 (ϱ • z) y β
theorem monotone_scaled_jacobian {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ h_loc_11591 h => by
  have e : ∀ i, h_loc_11591 • z ⊞₂ y i = (h_loc_11591 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [binary_sum_comm _ (ϱ • z ⊞₂ y i), binary_sum_comm (ϱ • z), Mri_100.block_add_smul_1, add_tsub_cancel_of_le h, binary_sum_comm]
  simpa only [← e] using jacobian_bound_add_common hm wed_100 hz (fun i => ϱ • z ⊞₂ y i) β (h_loc_11591 - ϱ)
theorem eventually_scaled_jacobian_bound {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, z.exists_computable_theta_level {a} = 0) (C : M.DescendingFiltration)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β + ε := by
  have hm' : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = 1 := C.siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ w i) 0 ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).represents_ultralimit_scalar_action (β i)) ε hε] with ϱ h_loc_1054
    rw [jacobian_shift_eq_zero_offset hm wed_100, jacobian_shift_eq_zero_offset hm' wed_100]
    simp only [binary_sum_comm (ϱ • z), ← Mri_100.scalar_action_add_left] at h_loc_1054 ⊢
    exact h_loc_1054
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).prime_weight_bound_of_uniform_estimate A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (Mri_100.tendsto_filtration_approx (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (MatrixMeasure_3.tendsto_interval_error_zero C (g := g) (ξ := A) (κ := κ) nonarchimedean_sum_le_one_mul)).2 (ε / 3) (by positivity)]
    with ϱ h_loc_1054 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [Mri_100.smul_step_bounds h_loc_1054]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.filtration_map_preserves_condition (ϱ • z ⊞₂ u) = ϱ • C.filtration_map_preserves_condition z ⊞₂ C.filtration_map_preserves_condition u := fun u => by
    rw [← C.induced_map_apply, C.siegel_value_le_of_polynomial_map.shadow_map_add_pair (by rw [matrix_family_pairing_comm, C.induced_map_apply, C.induced_map_apply, pairing_filtration_map C u _ cmp, matrix_family_pairing_comm]),
      C.siegel_value_le_of_polynomial_map.action_smul]; rfl
  have spe_100 := jacobian_bound_add_common hm' wed_100 (z := C.filtration_map_preserves_condition z) ((C.siegel_value_le_of_polynomial_map.projection_coloring_unit_invariant z).trans hz)
    (fun i => C.filtration_map_preserves_condition ((w i).prime_weight_bound_of_uniform_estimate A)) 0 ϱ
  simp only [← e] at spe_100
  have e1 := (jacobian_difference_le_sum_dist hm wed_100 (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).prime_weight_bound_of_uniform_estimate A) 0).trans
    (Finset.sum_le_sum fun i _ => (dist_translate_scaled_sum _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (jacobian_difference_le_sum_dist hm' wed_100 (fun i => C.filtration_map_preserves_condition ((w i).prime_weight_bound_of_uniform_estimate A)) (fun i => C.filtration_map_preserves_condition (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, spe_100,
    MatrixMeasure_3.interval_error_bound C hg (fun i => Mri_100.bounded_filtration_truncate (w i) A) h_loc_1054 hm wed_100 A.coe_nonneg]
end

end Ari_102
