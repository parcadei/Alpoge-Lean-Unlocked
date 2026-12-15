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
  rw [Z.left (b - ξ), Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem step_le_smul_add_step {ϱ : ℝ≥0} (h_loc_1054 : ϱ ≠ 0) (hy : y.BoundedFiltration ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  Mri_100.smul_step_bounds h_loc_1054 Z _ ▸ step_add_le_step_sum hy b

private theorem smul_add_step_le {ϱ : ℝ≥0} (h_loc_1054 : ϱ ≠ 0) (hy : y.BoundedFiltration ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  Mri_100.smul_step_bounds h_loc_1054 Z _ ▸ step_sum_le_step_sub hy b

def eventually_transfer_to_alg_closed_fields (z : Mri_100 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem transfer_nonneg (z : Mri_100 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ eventually_transfer_to_alg_closed_fields z g r :=
  sub_nonneg.2 (Mri_100.val_mono (z.anti (by linarith)))

theorem tendsto_transfer_zero {z : Mri_100 L} {g : ℝ} (nonarchimedean_sum_le_one_mul : z.exists_computable_theta_level {g} = 0) : Tendsto (eventually_transfer_to_alg_closed_fields z g) (𝓝 0) (𝓝 0) := by
  have c := (Mri_100.continuous_at_step_of_no_atom z nonarchimedean_sum_le_one_mul).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end ArithmeticHypotheses

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.DescendingFiltration) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).BoundedFiltration ξ)
  {ϱ : ℝ≥0} (h_loc_1054 : ϱ ≠ 0)
include hg hy h_loc_1054

omit [Fintype κ] in
theorem step_uniform_side {b : ℝ} (j : Fin (C.n + 1)) (nonproportional_of_distinct_unit_residues : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at nonproportional_of_distinct_unit_residues
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine nonproportional_of_distinct_unit_residues.imp (fun l i => (z.anti ?_).trans (step_le_smul_add_step h_loc_1054 (hy i) b)) fun l i => (smul_add_step_le h_loc_1054 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem indicator_le_interval_sum (wed_100 : integer_matrix_condition_4 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    eta_100 (matrix_subspace v fun i => (ϱ • z ⊞₂ y i).step b) - eta_100 (matrix_subspace v fun i => C.filtration_subspace_map Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (transfer_nonneg z _ (by positivity))
  by_cases mab_100 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := mab_100
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (matrix_subspace_measure_difference wed_100 C (fun i => step_le_smul_add_step h_loc_1054 (hy i) b) (fun i => smul_add_step_le h_loc_1054 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (Mri_100.val_mono (z.anti ?_)) (Mri_100.val_mono (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at mab_100
    rw [matrix_subspace_mass_eq wed_100 C fun k => step_uniform_side C hg hy h_loc_1054 k (mab_100 k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem interval_error_bound (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (hξ : 0 ≤ ξ) :
    differentiable_at_jacobian_det v (fun i => ϱ • z ⊞₂ y i) 0 - differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = 1 := by
    rw [← hm]
    show eta_100 (⊤ : C.transfer_invariant_valuation_predicate.Sub Unit) = eta_100 (⊤ : M.Sub Unit)
    rw [← (C.exists_filtration_transfer Unit).choose_spec.2.1]
    exact (C.exists_filtration_transfer Unit).choose_spec.1 ⊤
  have I₁ := integrable_weighted_coordinates hm wed_100 (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrable_weighted_coordinates hm' wed_100 (fun i => C.filtration_map_preserves_condition (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [differentiable_at_jacobian_det, differentiable_at_jacobian_det, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := indicator_le_interval_sum C hg hy h_loc_1054 wed_100 hξ b
    simp only [weighted_matrix_bound_1, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy h_loc_1054 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_interval_error_zero (nonarchimedean_sum_le_one_mul : ∀ a, z.exists_computable_theta_level {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * eventually_transfer_to_alg_closed_fields z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendsto_transfer_zero (nonarchimedean_sum_le_one_mul (g j))).comp r).const_mul _).const_mul _

end Ari_102.MatrixMeasure_3
