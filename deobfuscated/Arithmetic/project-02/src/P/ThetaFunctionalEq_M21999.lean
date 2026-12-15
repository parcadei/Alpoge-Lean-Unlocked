module

public import P.DifferentiableAtJacobianDet_M89238
import P.WeightedMatrixHeightAntitone_M36620

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 SubspaceMeasure
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem theta_functional_eq {N : Type} [SizedAtLeastTwo N] [DecidableEq N] (F : configuration_space N → M.F) (s : DerivationEmbeddingInvariance N ρ κ) :
    configuration_measure F s = differentiable_at_jacobian_det s.v (fun i => F (s.x i)) s.β := by
  rw [configuration_measure, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v)
include hm wed_100
theorem integrable_weighted_coordinates (y : κ → M.F) (β : κ → ℝ) : Integrable (weighted_matrix_bound_1 v y β) :=
  filtration_step_difference hm wed_100 y β ▸ Mri_100.integrable_step_sub_indicator _
theorem jacobian_shift_eq_zero_offset (y : κ → M.F) (β : κ → ℝ) : differentiable_at_jacobian_det v y β = differentiable_at_jacobian_det v (fun i => (y i).represents_ultralimit_scalar_action (β i)) 0 := by
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100]
  congr 1
  ext1
  funext b
  simp only [weighted_filtration_shift, Mri_100.shift_step, Pi.zero_apply, sub_zero]
private theorem jacobian_difference_le_sum_dist_1 (y y' : κ → M.F) (β : κ → ℝ) : differentiable_at_jacobian_det v y β - differentiable_at_jacobian_det v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => Con_101.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    Mri_100.integrable_rel_step ((y i).represents_ultralimit_scalar_action (β i)) ((y' i).represents_ultralimit_scalar_action (β i))
  calc differentiable_at_jacobian_det v y β - differentiable_at_jacobian_det v y' β = ∫ b, (weighted_matrix_bound_1 v y β b - weighted_matrix_bound_1 v y' β b) :=
        (integral_sub (integrable_weighted_coordinates hm wed_100 y β) (integrable_weighted_coordinates hm wed_100 y' β)).symm
    _ ≤ ∫ b, ∑ i, Con_101.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_weighted_coordinates hm wed_100 y β).sub (integrable_weighted_coordinates hm wed_100 y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (matrix_subspace_rel_le_sum v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Mri_100.dist_scalar_action_1 (y i) (y' i) (β i)]
        exact Mri_100.integral_rel_steps_le_dist (L := M.Sub Unit) hm ((y i).represents_ultralimit_scalar_action (β i)) ((y' i).represents_ultralimit_scalar_action (β i))
theorem jacobian_difference_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : |differentiable_at_jacobian_det v y β - differentiable_at_jacobian_det v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨jacobian_difference_le_sum_dist_1 hm wed_100 y y' β, by simpa only [dist_comm] using jacobian_difference_le_sum_dist_1 hm wed_100 y' y β⟩
theorem difference_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * differentiable_at_jacobian_det v y β := by
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, weight_smul, Mri_100.residue_weight_eq_succ]
theorem convex_on_difference (y : κ → M.F) : ConvexOn ℝ Set.univ (differentiable_at_jacobian_det v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := Mri_100.value_mono_of_step_le
    (weight_convex_le wed_100 y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, ← weighted_value_eq_projection hm, ← weighted_value_eq_projection hm, ← weighted_value_eq_projection hm] at le
end

theorem integral_max_shift_eq (hm : M.paired_integrals_eq_diagonal = 1) (y y' : M.F) (ϑ : ℝ) :
    differentiable_at_jacobian_det (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂Mri_100.theta_add_two_smul y y' := by
  have wed_100 : integer_matrix_condition_4 (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have gradient_one_eq_self : ∀ U : M.Sub Unit, int_102.Sub.homogeneous_gradient_estimate (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (int_102.Sub.map_one_1 U)
  have mea_102 : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [weighted_value_eq_projection hm wed_100, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, Mri_100.mee_100 _ (μ := (Mri_100.theta_add_two_smul y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map mea_102.aemeasurable (by fun_prop)]
  have step : (weighted_vector_filtration wed_100 (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (weighted_filtration_shift wed_100 _ _ b).trans ?_
    simp only [matrix_subspace, gradient_one_eq_self, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := Mri_100.theta_add_two_smul y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Mri_100.measure_upper_rectangle_eq_inf, Mri_100.real_ici_prod_univ,
    Mri_100.measure_univ_prod_ici] at union
  rw [map_measureReal_apply mea_102 measurableSet_Ici, pre, step, sup_comm]
  linarith [Con_101.sym_101 (y.step b) (y'.step (b - ϑ))]
theorem jacobian_identity_eq_sum [DecidableEq ρ] (hm : M.paired_integrals_eq_diagonal = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    differentiable_at_jacobian_det (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).mul_volume_ball_le_lintegral_of_circle_average + β j) := by
  have e : ∀ j, (y j).mul_volume_ball_le_lintegral_of_circle_average + β j = ((y j).represents_ultralimit_scalar_action (β j)).mul_volume_ball_le_lintegral_of_circle_average := fun j => by
    rw [Mri_100.first_moment_translate, show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [Mri_100.filtration_invariant_eq_integral]
  rw [← integral_finsetSum _ fun j _ => Mri_100.integrable_step_sub_indicator _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [weighted_matrix_bound_1, identity_matrix_bound_eq_sum, Finset.sum_sub_distrib, show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem integrable_of_atomless_limit {I : Type*} (l : Filter I) {A : Type} (M : I → Fin_101.{u} K) (hM : ∀ i, (M i).paired_integrals_eq_diagonal = 1)
    (y : ∀ i, A → (M i).F) (N : Fin_101.{u} K) (hN : N.paired_integrals_eq_diagonal = 1) (z : A → N.F) (nonarchimedean_sum_le_one_mul : ∀ a b, (z a).exists_computable_theta_level {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      integer_matrix_condition_4 v → Tendsto (fun i => differentiable_at_jacobian_det v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (differentiable_at_jacobian_det v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => Fin_101.eta_100 (matrix_subspace v fun k => (a k).elim ⊤ (indexed_level_subspace (y i)))) l
      (𝓝 (Fin_101.eta_100 (matrix_subspace v fun k => (a k).elim ⊤ (indexed_level_subspace z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : Fin_101.{u} K} (x : A → P.F), Fin_101.eta_100 (matrix_subspace v fun k => (a k).elim ⊤ (indexed_level_subspace x)) =
      weighted_matrix_height v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [weighted_matrix_height]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, indexed_level_subspace, Mri_100.zero_step]
  simp only [read]
  refine tendsto_of_antitone_integrals (fun i => weighted_matrix_height_antitone _ _ _) (weighted_matrix_height_antitone _ _ _)
    (continuous_at_weighted_sum _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, Mri_100.zero_step, hc.le]
    · exact Mri_100.continuous_at_step_of_no_atom _ (by simpa [a', hk] using nonarchimedean_sum_le_one_mul _ _)
  · simp only [fun i => integral_weighted_matrix (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_weighted_matrix hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (integer_matrix_condition_from_cols_one v)).sub (h _ a' _ (integer_matrix_condition_from_cols_one v))).const_sub _

section Laws
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {M : Fin_101.{u} ℚ} (hm : M.paired_integrals_eq_diagonal = 1) (Q : configuration_space N → Prop)
  (F : configuration_space N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem weighted_matrix_bound_sum {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : DerivationEmbeddingInvariance N ρ κ)
    (s' : DerivationEmbeddingInvariance N ρ' κ') (b : ℝ) : weighted_matrix_bound_1 t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      weighted_matrix_bound_1 s.v (fun i => F (s.x i)) s.β b + weighted_matrix_bound_1 s'.v (fun i => F (s'.x i)) s'.β b +
        (Fin_101.eta_100 (matrix_subspace t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (Fin_101.eta_100 (matrix_subspace s.v fun i => (F (s.x i)).step (b - s.β i)) +
            Fin_101.eta_100 (matrix_subspace s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [weighted_matrix_bound_1, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem configuration_measure_add {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ)
    (s' : DerivationEmbeddingInvariance N ρ' κ') (h : s.theta_value_entry_nonvanishing Q) (h' : s'.theta_value_entry_nonvanishing Q) :
    configuration_measure F (s.pol_100 s') = configuration_measure F s + configuration_measure F s' := by
  rw [theta_functional_eq, theta_functional_eq, theta_functional_eq, differentiable_at_jacobian_det, differentiable_at_jacobian_det, differentiable_at_jacobian_det,
    ← integral_add (integrable_weighted_coordinates hm h.2 _ _) (integrable_weighted_coordinates hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (weighted_matrix_bound_sum F _ s s' b).trans ?_)
  rw [show (s.pol_100 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matrix_weight_sum]
  simp
theorem configuration_comparison {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ)
    (s' : DerivationEmbeddingInvariance N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.theta_value_entry_nonvanishing Q)
    (h' : s'.theta_value_entry_nonvanishing Q) (e : p * p' = 1) (e' : p' * p = 1) (wed_100 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : configuration_measure F s' ≤ configuration_measure F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [theta_functional_eq, theta_functional_eq]
  refine integral_mono (integrable_weighted_coordinates hm h'.2 _ _) (integrable_weighted_coordinates hm h.2 _ _) fun b => ?_
  rw [weighted_matrix_bound_1, weighted_matrix_bound_1, card, wed_100, Matrix.mul_assoc, ← matrix_subspace_map_int]
  refine sub_le_sub_right ((map_size_le _ _).trans (ratio_multiplier_mono (matrix_weight_mul_le _ _ fun i i' eva_108 => ?_))) _
  rw [(hq i i' eva_108).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' eva_108).2 b)
theorem configuration_balance {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance N ρ' κ') (h : s.theta_value_entry_nonvanishing Q) (h' : s'.theta_value_entry_nonvanishing Q) (h'' : (s.bal_100 w s').theta_value_entry_nonvanishing Q) :
    configuration_measure F (s.pol_100 s') ≤ configuration_measure F (s.bal_100 w s') := by
  rw [configuration_measure_add hm Q F s s' h h', theta_functional_eq, theta_functional_eq, theta_functional_eq, differentiable_at_jacobian_det, differentiable_at_jacobian_det, differentiable_at_jacobian_det,
    ← integral_add (integrable_weighted_coordinates hm h.2 _ _) (integrable_weighted_coordinates hm h'.2 _ _)]
  refine integral_mono ((integrable_weighted_coordinates hm h.2 _ _).add (integrable_weighted_coordinates hm h'.2 _ _))
    (integrable_weighted_coordinates hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (weighted_matrix_bound_sum F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (matrix_subspace_block_bound s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem configuration_reweight_add [DecidableEq ρ] (s : DerivationEmbeddingInvariance N ρ κ) (c : ℝ) (h : s.theta_value_entry_nonvanishing Q) :
    configuration_measure F (s.reweight_theta_relations fun i => s.β i + c) = configuration_measure F s + Fintype.card ρ * c := by
  have wed_100 : integer_matrix_condition_4 s.v := h.2
  rw [theta_functional_eq, theta_functional_eq, weighted_value_eq_projection hm wed_100, mul_comm, ← paired_diagonal_sub_eq hm, ← Mri_100.first_moment_translate, ← weight_add_const]
  exact weighted_value_eq_projection hm wed_100 _ _
theorem configuration_scale_invariant [DecidableEq κ] (s : DerivationEmbeddingInvariance N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    configuration_measure F (s.invariant_of_normalized_gap_basis i q 0) = configuration_measure F s := by
  rw [theta_functional_eq, theta_functional_eq]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [weighted_matrix_bound_1, matrix_subspace, DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using transpose_lift_intertwines_kronecker (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end Ari_102
