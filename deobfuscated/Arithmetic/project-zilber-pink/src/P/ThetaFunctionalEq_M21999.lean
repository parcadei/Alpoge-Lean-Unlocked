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
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold configuration_measure
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem gradient_one_eq_self (U : M.Sub Unit) : int_102.Sub.homogeneous_gradient_estimate (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [int_102.Sub.mem_scalar_family_iff]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v)
include hm wed_100
theorem integrable_weighted_coordinates (y : κ → M.F) (β : κ → ℝ) : Integrable (weighted_matrix_bound_1 v y β) := by
  rw [filtration_step_difference hm wed_100]; exact Mri_100.integrable_step_sub_indicator _
theorem jacobian_shift_eq_zero_offset (y : κ → M.F) (β : κ → ℝ) : differentiable_at_jacobian_det v y β = differentiable_at_jacobian_det v (fun i => (y i).represents_ultralimit_scalar_action (β i)) 0 := by
  simp only [differentiable_at_jacobian_det, weighted_matrix_bound_1, Mri_100.shift_step, Pi.zero_apply, sub_zero]
theorem jacobian_difference_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : |differentiable_at_jacobian_det v y β - differentiable_at_jacobian_det v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, differentiable_at_jacobian_det v z 0 - differentiable_at_jacobian_det v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => Mri_100.integrable_rel_step (z i) (z' i)
    rw [differentiable_at_jacobian_det, differentiable_at_jacobian_det, ← integral_sub (integrable_weighted_coordinates hm wed_100 z 0) (integrable_weighted_coordinates hm wed_100 z' 0)]
    calc _ ≤ ∫ b, ∑ i, Con_101.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrable_weighted_coordinates hm wed_100 z 0).sub (integrable_weighted_coordinates hm wed_100 z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [weighted_matrix_bound_1] using
                matrix_subspace_rel_le_sum v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, Con_101.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          Mri_100.integral_rel_steps_le_dist (Fin_101.weight_integral_eq_double_sum.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).represents_ultralimit_scalar_action (β i)) fun i => (y' i).represents_ultralimit_scalar_action (β i)
  simp only [Mri_100.dist_scalar_action_1, ← jacobian_shift_eq_zero_offset hm wed_100] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem difference_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * differentiable_at_jacobian_det v y β := by
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, weight_smul, Mri_100.residue_weight_eq_succ]
theorem convex_on_difference (y : κ → M.F) : ConvexOn ℝ Set.univ (differentiable_at_jacobian_det v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := Mri_100.value_mono_of_step_le
    (weight_convex_le wed_100 y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ, ← weighted_value_eq_projection hm wed_100, ← weighted_value_eq_projection hm wed_100,
    ← weighted_value_eq_projection hm wed_100] at this
end

theorem integral_max_shift_eq (hm : M.paired_integrals_eq_diagonal = 1) (y y' : M.F) (ϑ : ℝ) :
    differentiable_at_jacobian_det (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂Mri_100.theta_add_two_smul y y' := by
  have wed_100 : integer_matrix_condition_4 (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := weighted_vector_filtration wed_100 (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (weighted_filtration_shift wed_100 _ _ b).trans ?_
    simp [matrix_subspace, iSup_bool_eq, gradient_one_eq_self, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.exists_computable_theta_level = (Mri_100.theta_add_two_smul y y').map fun p => max p.1 (p.2 + ϑ) := Mri_100.mee_100 J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := Mri_100.theta_add_two_smul y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Mri_100.measure_upper_rectangle_eq_inf, Mri_100.real_ici_prod_univ,
      Mri_100.measure_univ_prod_ici] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [Con_101.sym_101 (y.step a) (y'.step (a - ϑ))]
  rw [weighted_value_eq_projection hm wed_100, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem jacobian_identity_eq_sum [DecidableEq ρ] (hm : M.paired_integrals_eq_diagonal = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    differentiable_at_jacobian_det (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).mul_volume_ball_le_lintegral_of_circle_average + β j) := by
  have e : ∀ j, (y j).mul_volume_ball_le_lintegral_of_circle_average + β j = ∫ b, (val (((y j).represents_ultralimit_scalar_action (β j)).step b) -
      if b < 0 then paired_integrals_eq_diagonal (M.Sub Unit) else 0) := fun j => by
    rw [← Mri_100.filtration_invariant_eq_integral, Mri_100.first_moment_translate, Fin_101.weight_integral_eq_double_sum, hm, mul_one]
  simp only [e, differentiable_at_jacobian_det]
  rw [← integral_finsetSum _ fun j _ => Mri_100.integrable_step_sub_indicator _]
  congr 1; funext b
  simp only [weighted_matrix_bound_1, identity_matrix_bound_eq_sum, Mri_100.shift_step, Fin_101.val_eq_ratio_multiplier, Fin_101.weight_integral_eq_double_sum, hm,
    Finset.sum_sub_distrib]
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
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : Fin_101.{u} K} (w : A → L.F),
      Fin_101.eta_100 (matrix_subspace v fun k => (a k).elim ⊤ (indexed_level_subspace w)) =
      weighted_matrix_height v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold weighted_matrix_height
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [indexed_level_subspace, Mri_100.zero_step]
  have hI : ∀ {L : Fin_101.{u} K} (hL : L.paired_integrals_eq_diagonal = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, weighted_matrix_height v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (differentiable_at_jacobian_det (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          differentiable_at_jacobian_det (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => integral_weighted_matrix (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendsto_of_antitone_integrals (g := fun i => weighted_matrix_height v (fun k => (a' k).elim 0 (y i)) β)
    (G := weighted_matrix_height v (fun k => (a' k).elim 0 z) β) (fun i => weighted_matrix_height_antitone _ _ _) (weighted_matrix_height_antitone _ _ _)
    (continuous_at_weighted_sum _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [Mri_100.zero_step, (Set.mem_Iio.1 hc).le]
    | some p => simpa using Mri_100.continuous_at_step_of_no_atom (z p.1) (nonarchimedean_sum_le_one_mul p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := integer_matrix_condition_from_cols_one (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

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
  simp only [theta_functional_eq, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, differentiable_at_jacobian_det]
  rw [← integral_add (integrable_weighted_coordinates hm h.2 _ _) (integrable_weighted_coordinates hm h'.2 _ _)]
  congr 1; funext b
  rw [weighted_matrix_bound_sum, matrix_weight_sum]
  simp
theorem configuration_comparison {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ)
    (s' : DerivationEmbeddingInvariance N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.theta_value_entry_nonvanishing Q)
    (h' : s'.theta_value_entry_nonvanishing Q) (e : p * p' = 1) (e' : p' * p = 1) (wed_100 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : configuration_measure F s' ≤ configuration_measure F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : cast_int_matrix ℚ p' * cast_int_matrix ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [theta_functional_eq, theta_functional_eq]
  refine integral_mono (integrable_weighted_coordinates hm h'.2 _ _) (integrable_weighted_coordinates hm h.2 _ _) fun b => ?_
  simp only [weighted_matrix_bound_1, hc]
  refine sub_le_sub_right ?_ _
  rw [wed_100, Matrix.mul_assoc, ← matrix_subspace_map_int, bounded_ratio_of_right_inverse hp]
  refine ratio_multiplier_mono (matrix_weight_mul_le _ _ fun i i' eva_108 => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' eva_108
  rw [hx]; exact (F _).anti (by linarith)
theorem configuration_balance {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : DerivationEmbeddingInvariance N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance N ρ' κ') (h : s.theta_value_entry_nonvanishing Q) (h' : s'.theta_value_entry_nonvanishing Q) (h'' : (s.bal_100 w s').theta_value_entry_nonvanishing Q) :
    configuration_measure F (s.pol_100 s') ≤ configuration_measure F (s.bal_100 w s') := by
  rw [configuration_measure_add hm Q F s s' h h']
  simp only [theta_functional_eq, DerivationEmbeddingInvariance.bal_100, differentiable_at_jacobian_det]
  rw [← integral_add (integrable_weighted_coordinates hm h.2 _ _) (integrable_weighted_coordinates hm h'.2 _ _)]
  refine integral_mono ((integrable_weighted_coordinates hm h.2 _ _).add (integrable_weighted_coordinates hm h'.2 _ _))
    (integrable_weighted_coordinates hm h''.2 _ _) fun b => ?_
  have := matrix_subspace_block_bound s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [weighted_matrix_bound_sum]
  linarith
theorem configuration_reweight_add [DecidableEq ρ] (s : DerivationEmbeddingInvariance N ρ κ) (c : ℝ) (h : s.theta_value_entry_nonvanishing Q) :
    configuration_measure F (s.reweight_theta_relations fun i => s.β i + c) = configuration_measure F s + Fintype.card ρ * c := by
  have wed_100 : integer_matrix_condition_4 s.v := h.2
  rw [theta_functional_eq, theta_functional_eq]
  simp only [DerivationEmbeddingInvariance.reweight_theta_relations]
  rw [weighted_value_eq_projection hm wed_100, weighted_value_eq_projection hm wed_100, weight_add_const, Mri_100.first_moment_translate, Fin_101.paired_diagonal_sub_eq, hm]
  ring
theorem configuration_scale_invariant [DecidableEq κ] (s : DerivationEmbeddingInvariance N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    configuration_measure F (s.invariant_of_normalized_gap_basis i q 0) = configuration_measure F s := by
  have e : ∀ U : κ → M.Sub Unit, matrix_subspace (s.invariant_of_normalized_gap_basis i q 0).v U = matrix_subspace s.v U := fun U => by
    unfold matrix_subspace
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis] using transpose_lift_intertwines_kronecker (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, hk]
  simp only [theta_functional_eq, differentiable_at_jacobian_det, weighted_matrix_bound_1, e]
  simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis]
end Laws

end Ari_102
