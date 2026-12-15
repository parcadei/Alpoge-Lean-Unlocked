module

public import P.Closed_M69452
public import P.Core_M09732
import P.ProjectionColoringReplicate_M67106
import P.InfStepLeSumStep_M77897

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.GaussSumFactorizationData
open MetricCone SubspaceMeasure
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem step_family_weight_bound (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲)
    (c' : int_102.Closed_1 h_arg_9097) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h_arg_9097 Unit)
    (β : κ → ℝ) : differentiable_at_jacobian_det v (fun i => y i ⊞₂ z) β = differentiable_at_jacobian_det v y β + Fintype.card ρ * z.mul_volume_ball_le_lintegral_of_circle_average := by
  refine le_antisymm (by simpa only [binary_sum_comm z] using jacobian_det_projection_bound hm wed_100 z y β) ?_
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, ← MatrixMeasure_3.projection_coloring_replicate, ← Mri_100.filtration_sum_projection]
  refine Mri_100.value_mono_of_step_le (Mri_100.convolution_step_le fun a b => ?_)
  rw [weighted_filtration_shift, weighted_filtration_shift, Fin_101.pow_step, integral_matrix_block_compatibility, ← h.subspace_product_inf c c' _ (fun i => hy i _) (hz b),
    ← integral_matrix_block_compatibility]
  refine monotone_matrix_subspace v fun i => ?_
  rw [add_sub_right_comm]
  exact Mri_100.inf_step_le_sum_step_1 _ _ _ _

end Ari_102.GaussSumFactorizationData
