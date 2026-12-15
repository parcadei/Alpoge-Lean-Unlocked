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

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v)
include hm wed_100
theorem jacobian_det_projection_bound (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => z ⊞₂ y i) β ≤ differentiable_at_jacobian_det v y β + Fintype.card ρ * z.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, ← MatrixMeasure_3.projection_coloring_replicate, add_comm, ← Mri_100.filtration_sum_projection]
  exact Mri_100.value_mono_of_step_le (MatrixMeasure_3.weighted_vector_step wed_100 z y β)
theorem jacobian_bound_map_le {M' : Fin_101.{u} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) β ≤ differentiable_at_jacobian_det v y β :=
  integral_mono (integrable_weighted_coordinates (d.paired_integrals_eq_diagonal.trans hm) wed_100 _ β) (integrable_weighted_coordinates hm wed_100 y β)
    fun _ => sub_le_sub_right (MatrixMeasure_3.matrix_subspace_measure_lower_bound d _) _
theorem monotone_scaled_jacobian {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ h_loc_11591 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [binary_sum_comm, ← Mri_100.block_add_smul_1, binary_sum_comm, binary_sum_comm (y i)]
  simp only [split]
  simpa [Mri_100.residue_weight_eq_succ, hz] using jacobian_det_projection_bound hm wed_100 (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem filtered_translation_comparison {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (C : M.DescendingFiltration)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i)) β ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β := by
  have local_derivation_defect_le : ∀ x, matrix_family_bilinear_form (C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit z) (C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) = matrix_family_bilinear_form z x := fun x => C.germ_rigidity_of_local_constancy hC (by
    rw [matrix_family_bilinear_form, dist_add_right_1, norm_add_sq_1, pairing_self_eq_norm_sq]
    ring)
  have box : ∀ i, C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i) = C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (ϱ • z) ⊞₂ C.filtration_map_preserves_condition (y i) := fun i =>
    C.siegel_value_le_of_polynomial_map.shadow_map_add_pair (by rw [C.siegel_value_le_of_polynomial_map.action_smul, bilinear_form_smul_left, bilinear_form_smul_left, local_derivation_defect_le])
  simp only [box]
  simpa [C.siegel_value_le_of_polynomial_map.projection_coloring_unit_invariant, Mri_100.residue_weight_eq_succ, hz] using
    jacobian_det_projection_bound (C.siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.trans hm) wed_100 (C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (ϱ • z)) (fun i => C.filtration_map_preserves_condition (y i)) β
private theorem eventually_filtered_translation_bound {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, z.exists_computable_theta_level {a} = 0) (C : M.DescendingFiltration)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).BoundedFiltration ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) 0 ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(MatrixMeasure_3.tendsto_interval_error_zero (κ := κ) (g := g) (ξ := ξ) C nonarchimedean_sum_le_one_mul).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small h_loc_1054
  linarith [MatrixMeasure_3.interval_error_bound C hg hy h_loc_1054 hm wed_100 ξ.2, filtered_translation_comparison hm wed_100 hz C hC y 0 ϱ]
theorem eventually_scaled_jacobian_bound {z : M.F} (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, z.exists_computable_theta_level {a} = 0) (C : M.DescendingFiltration)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).represents_ultralimit_scalar_action (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).prime_weight_bound_of_uniform_estimate n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => Mri_100.tendsto_dist_approx_zero (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = 1 := C.siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.trans hm
  have h_loc_5371 : differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition ((x i).prime_weight_bound_of_uniform_estimate n)) 0 - differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).prime_weight_bound_of_uniform_estimate n) := by
    refine (le_abs_self _).trans ((jacobian_difference_le_sum_dist hm' wed_100 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [Fin_101.DescendingFiltration.induced_map_apply, dist_comm] using C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul (x i) ((x i).prime_weight_bound_of_uniform_estimate n)
  filter_upwards [eventually_filtered_translation_bound hm wed_100 hz nonarchimedean_sum_le_one_mul C hC (fun i => Mri_100.bounded_filtration_truncate (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have mab_100 : differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ x i) 0 - differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ (x i).prime_weight_bound_of_uniform_estimate n) 0 ≤
      ∑ i, dist (x i) ((x i).prime_weight_bound_of_uniform_estimate n) := by
    refine (le_abs_self _).trans ((jacobian_difference_le_sum_dist hm wed_100 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_translate_scaled_sum (ϱ • z) (x i) (ϱ • z) ((x i).prime_weight_bound_of_uniform_estimate n)
  have raise : differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) β = differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [jacobian_shift_eq_zero_offset hm wed_100 _ β, x, binary_sum_comm (ϱ • z), Mri_100.scalar_action_add_left]
  have h_loc_21991 : differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β = differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (x i)) 0 := jacobian_shift_eq_zero_offset hm' wed_100 _ β
  linarith
end

end Ari_102
