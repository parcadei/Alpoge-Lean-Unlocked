module

public import P.ProjectionColoringReplicate_M67106
public import P.ThetaFunctionalEq_M21999
import P.InfStepLeSumStep_M77897

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MatrixMeasure_3
open MetricCone SubspaceMeasure Fin_101
universe u

section ArithmeticHypotheses
variable {L : Type*} [CompleteValuedLattice L] {Z y : Mri_100 L} {ξ : ℝ}

theorem step_add_le_step_sum (hy : y.BoundedFiltration ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := Mri_100.inf_step_le_sum_step_1 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem step_sum_le_step_sub (hy : y.BoundedFiltration ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine Mri_100.convolution_step_le (z := Z.represents_ultralimit_scalar_action ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def eventually_transfer_to_alg_closed_fields (z : Mri_100 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem transfer_nonneg (z : Mri_100 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ eventually_transfer_to_alg_closed_fields z g r :=
  sub_nonneg.2 (Mri_100.val_mono (z.anti (by linarith)))

theorem tendsto_transfer_zero {z : Mri_100 L} {g : ℝ} (nonarchimedean_sum_le_one_mul : z.exists_computable_theta_level {g} = 0) : Tendsto (eventually_transfer_to_alg_closed_fields z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuous_at_step_of_no_atom nonarchimedean_sum_le_one_mul).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end ArithmeticHypotheses

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.DescendingFiltration) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).BoundedFiltration ξ)
  {ϱ : ℝ≥0} (h_loc_1054 : ϱ ≠ 0)
include hg hy h_loc_1054

omit [Fintype κ] in
theorem step_uniform_side {b : ℝ} (j : Fin (C.n + 1)) (nonproportional_of_distinct_unit_residues : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [Mri_100.smul_step_bounds h_loc_1054, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h_loc_1054)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_add_le_step_sum (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => nonproportional_of_distinct_unit_residues ⟨h, l⟩
    exact .inr fun i => (step_sum_le_step_sub (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem indicator_le_interval_sum (wed_100 : integer_matrix_condition_4 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    eta_100 (matrix_subspace v fun i => (ϱ • z ⊞₂ y i).step b) - eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 h_loc_1054.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (transfer_nonneg z _ (by positivity))) b
  by_cases mab_100 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := mab_100
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine matrix_subspace_measure_difference wed_100 C (fun i => le_trans ?_ (step_add_le_step_sum (hy i) b))
      (fun i => (step_sum_le_step_sub (hy i) b).trans ?_) fun k => ?_
    · rw [Mri_100.smul_step_bounds h_loc_1054]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [Mri_100.smul_step_bounds h_loc_1054]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [matrix_subspace_mass_eq wed_100 C fun j => step_uniform_side C hg hy h_loc_1054 j fun hj => mab_100 ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem interval_error_bound (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (hξ : 0 ≤ ξ) :
    differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) 0 - differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_weighted_coordinates hm wed_100 (fun i => ϱ • z ⊞₂ y i) 0
  have is_integral_of_jet_coordinates := integrable_weighted_coordinates (C.siegel_value_le_of_polynomial_map.paired_integrals_eq_diagonal.trans hm) wed_100 (fun i => C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i)) 0
  have exists_smooth_cutoff_ball : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [differentiable_at_jacobian_det, differentiable_at_jacobian_det, ← integral_sub int is_integral_of_jet_coordinates]
  refine le_of_le_of_eq (integral_mono (int.sub is_integral_of_jet_coordinates) (integrable_finsetSum Finset.univ fun j _ => exists_smooth_cutoff_ball j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact indicator_le_interval_sum C hg hy h_loc_1054 wed_100 hξ b
  · rw [integral_finsetSum _ fun j _ => exists_smooth_cutoff_ball j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy h_loc_1054 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_interval_error_zero (nonarchimedean_sum_le_one_mul : ∀ a, z.exists_computable_theta_level {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_transfer_zero (nonarchimedean_sum_le_one_mul (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end Ari_102.MatrixMeasure_3
