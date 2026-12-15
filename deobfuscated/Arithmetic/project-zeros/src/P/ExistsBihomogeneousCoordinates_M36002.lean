module
public import P.Full_M02596

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace PositiveUnitWeights
variable (W : PositiveUnitWeights) {ρ κ ρ' κ' : Type}

theorem eventual_residue_model_ball {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : (W.exists_ball_eventually_regular x).EventualResidueModel :=
  Exists.elim h fun _ hI => ⟨_, W.finite_filtration_bi_union hI⟩

theorem normalized_gap_basis_transform [DecidableEq ρ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (h : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    (s.transform_theta_relations W.exists_ball_eventually_regular).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
  ⟨fun i => W.eventual_residue_model_ball (h.1 i), h.2⟩

theorem balanced_indices_under_theta_transform (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ') :
    (s.bal_100 u s').transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).bal_100 u (s'.transform_theta_relations W.exists_ball_eventually_regular) := by
  unfold DerivationEmbeddingInvariance.bal_100 DerivationEmbeddingInvariance.transform_theta_relations
  congr 1
  funext i
  cases i <;> rfl

private theorem observable_sum_of_disjoint_supports (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ') :
    (s.pol_100 s').transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).pol_100 (s'.transform_theta_relations W.exists_ball_eventually_regular) :=
  W.balanced_indices_under_theta_transform s 0 s'

theorem regular_ball_distance_bound (x x' : configuration_space prime_measure_index) (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).transform_theta_relations W.exists_ball_eventually_regular = DerivationEmbeddingInvariance.exi_114 (W.exists_ball_eventually_regular x) (W.exists_ball_eventually_regular x') ϑ := by
  unfold DerivationEmbeddingInvariance.exi_114 DerivationEmbeddingInvariance.transform_theta_relations
  congr 1
  funext b
  cases b <;> rfl

theorem transform_scale_eval (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.eval_weighted_homogeneous_scale ξ).transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).eval_weighted_homogeneous_scale ξ := by
  unfold DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale DerivationEmbeddingInvariance.transform_theta_relations
  congr 1
  funext i
  exact W.regular_map_weighted_scale hξ _

theorem transform_theta_eq [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel)
    {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : admissible_permutation g) : ∃ g', admissible_permutation g' ∧
      (s.transform_theta_relations (configuration_space.move g)).transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).transform_theta_relations (configuration_space.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := configuration_space.exists_common_number_field_extension s.x hs.1
  obtain ⟨g', hg', e⟩ := W.extend_algebraically_independent_coordinates (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold DerivationEmbeddingInvariance.transform_theta_relations
  congr 1
  funext i
  exact e _ ((hI₁ i).finite_left_continuous_filtration_mono Finset.subset_union_right)

theorem transform_theta_comp {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {I I' : Finset prime_measure_index} {x' : configuration_space prime_measure_index} (hs : s.power_series_evaluation_condition I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') :
    (s.transform_theta_relations fun x => x.add x').transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).transform_theta_relations fun x => x.add (W.exists_ball_eventually_regular x') := by
  unfold DerivationEmbeddingInvariance.transform_theta_relations
  congr 1
  funext i
  exact W.regular_map_add (hs i) hx' hd
end PositiveUnitWeights

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space prime_measure_index → Prop}

private theorem normalized_gap_basis_sum_1 {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (h : s.theta_value_entry_nonvanishing Q) (h' : s'.theta_value_entry_nonvanishing Q) :
    (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

private theorem normalized_gap_basis_of_forall {x : ρ → configuration_space prime_measure_index} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).theta_value_entry_nonvanishing Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem eventual_residue_model_of_positive_scale {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) {ξ : ℝ} (hξ : 0 < ξ) : (x.eval_weighted_homogeneous_scale ξ).EventualResidueModel :=
  Exists.elim h fun _ hI => ⟨_, hI.eval_weighted_homogeneous_scale hξ⟩

structure WeightedThetaConvergence {I : Type*} (l : Filter I) (W : I → PositiveUnitWeights) (f f' : prime_measure_space_type prime_measure_index) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ), s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel →
    Tendsto (fun i => f (s.transform_theta_relations (W i).exists_ball_eventually_regular)) l (𝓝 (f' s))

namespace WeightedThetaConvergence
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → PositiveUnitWeights} {f f' : prime_measure_space_type prime_measure_index} (lim : WeightedThetaConvergence l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) (hs' : s'.theta_value_entry_nonvanishing configuration_space.EventualResidueModel)
    (h : ∀ i, f (s.transform_theta_relations (W i).exists_ball_eventually_regular) = f (s'.transform_theta_relations (W i).exists_ball_eventually_regular)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) (hs' : s'.theta_value_entry_nonvanishing configuration_space.EventualResidueModel)
    (h : ∀ i, f (s.transform_theta_relations (W i).exists_ball_eventually_regular) ≤ f (s'.transform_theta_relations (W i).exists_ball_eventually_regular)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem exists_bihomogeneous_coordinates (h : EquivariantRadialContraction configuration_space.EventualResidueModel f) : EquivariantRadialContraction configuration_space.EventualResidueModel f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (normalized_gap_basis_sum_1 hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [PositiveUnitWeights.observable_sum_of_disjoint_supports, h.add _ _ ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (normalized_gap_basis_of_forall hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).exists_ball_eventually_regular (x j)) β fun j => (W i).eventual_residue_model_ball (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p wed_100 hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs') hpp hp'p wed_100
      fun a b hq => ⟨congrArg (W i).exists_ball_eventually_regular (hx a b hq).1, (hx a b hq).2⟩
  exi_200 s u s' hs hs' hb := by
    refine lim.le (normalized_gap_basis_sum_1 hs hs') hb fun i => ?_
    have hb' := (W i).normalized_gap_basis_transform hb
    rw [PositiveUnitWeights.balanced_indices_under_theta_transform] at hb'
    rw [PositiveUnitWeights.observable_sum_of_disjoint_supports, PositiveUnitWeights.balanced_indices_under_theta_transform]
    exact h.exi_200 _ u _ ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs') hb'
  move s g hs hg := by
    have wed_100 : (s.transform_theta_relations (configuration_space.move g)).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq wed_100 hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).transform_theta_eq hs hg
    rw [e]
    exact h.move _ g' ((W i).normalized_gap_basis_transform hs) hg'
  context s I I' x' hs h_mem_2399 hx' h_mem_1888 hd := by
    have wed_100 : (s.transform_theta_relations fun x => x.add x').theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
      ⟨fun i => ⟨_, (h_mem_2399 i).add h_mem_1888 hd⟩, hs.2⟩
    refine lim.eq wed_100 hs fun i => ?_
    rw [(W i).transform_theta_comp h_mem_2399 h_mem_1888 hd]
    exact h.context _ _ _ _ ((W i).normalized_gap_basis_transform hs) (fun j => (W i).finite_filtration_bi_union (h_mem_2399 j)) ((W i).eventual_residue_model_ball hx')
      ((W i).finite_filtration_bi_union h_mem_1888) ((W i).disjoint_singleton_of_level_ne hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.reweight_theta_relations fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).normalized_gap_basis_transform hs)).symm)

theorem eval_weighted_homogeneous_scale {Δ : ℕ → prime_measure_space_type prime_measure_index} (h : IntegralProjectiveFamily configuration_space.EventualResidueModel f Δ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : f' (s.eval_weighted_homogeneous_scale ξ) = ξ * f' s := by
  have wed_100 : (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := ⟨fun i => eventual_residue_model_of_positive_scale (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ wed_100) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).transform_scale_eval s hξ]
  exact (h.scale _ ξ hξ ((W i).normalized_gap_basis_transform hs)).symm

theorem convex_on_reweight {Δ : ℕ → prime_measure_space_type prime_measure_index} (h : IntegralProjectiveFamily configuration_space.EventualResidueModel f Δ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    ConvexOn ℝ Set.univ fun β => f' (s.reweight_theta_relations β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.reweight_theta_relations γ).transform_theta_relations (W i).exists_ball_eventually_regular)) l (𝓝 (f' (s.reweight_theta_relations γ))) :=
    fun γ => lim.tendsto (s.reweight_theta_relations γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).normalized_gap_basis_transform hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem prime_family_compatible_of_local {Δ Δ' : ℕ → prime_measure_space_type prime_measure_index} (h : PrimeFamilyCompatibility configuration_space.EventualResidueModel f Δ)
    (h_loc_2482 : ∀ ℓ : ℕ, ℓ.Prime → WeightedThetaConvergence l W (Δ ℓ) (Δ' ℓ)) : PrimeFamilyCompatibility configuration_space.EventualResidueModel f' Δ' where
  exists_bihomogeneous_coordinates ℓ hℓ := (h_loc_2482 ℓ hℓ).exists_bihomogeneous_coordinates (h.exists_bihomogeneous_coordinates ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (h_loc_2482 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((h_loc_2482 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).normalized_gap_basis_transform hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, exists_bounded_multiplicities, submodule_dimension_bound_of_span⟩ := limit_of_functional_bounds l s.v s.β
      (fun i β => f ((s.reweight_theta_relations β).transform_theta_relations (W i).exists_ball_eventually_regular)) (fun β => f' (s.reweight_theta_relations β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.transform_theta_relations (W i).exists_ball_eventually_regular) - Δ ℓ (s.transform_theta_relations (W i).exists_ball_eventually_regular)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.reweight_theta_relations β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_loc_2482 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).normalized_gap_basis_transform hs) P hP)
    exact ⟨sh, w, share, exists_bounded_multiplicities, submodule_dimension_bound_of_span.trans (le_add_of_nonneg_right hε.le)⟩
end WeightedThetaConvergence

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem exists_uniform_transform_bound {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    ∃ C, ∀ W : PositiveUnitWeights, P.J (s.transform_theta_relations W.exists_ball_eventually_regular) ≤ C := by
  have z : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).EventualResidueModel := ⟨∅, configuration_space.empty_configuration_filtration⟩
  refine ⟨differentiable_at_jacobian_det s.v (fun _ => P.F configuration_space.exists_bounded_local_ideal_expansion) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.exists_ball_eventually_regular (s.x i)).EventualResidueModel := fun i => W.eventual_residue_model_ball (hs.1 i)
  have hd : ∀ i, dist (P.F (W.exists_ball_eventually_regular (s.x i))) (P.F configuration_space.exists_bounded_local_ideal_expansion) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.dist_eq_configuration_dist eventual_residue_model_closure P.model (hx i) z hI.filtration_agrees_on_finset, hI.configuration_dist_zero, W.norm_eventual_regular_eq (hs.1 i)]
  rw [← P.rep.deg _ (W.normalized_gap_basis_transform hs), theta_functional_eq]
  show differentiable_at_jacobian_det s.v (fun i => P.F (W.exists_ball_eventually_regular (s.x i))) s.β ≤ _
  have e := jacobian_difference_le_sum_dist P.rep.mass hs.2 (fun i => P.F (W.exists_ball_eventually_regular (s.x i))) (fun _ => P.F configuration_space.exists_bounded_local_ideal_expansion) s.β
  simp only [hd] at e
  linarith [le_abs_self (differentiable_at_jacobian_det s.v (fun i => P.F (W.exists_ball_eventually_regular (s.x i))) s.β - differentiable_at_jacobian_det s.v (fun _ => P.F configuration_space.exists_bounded_local_ideal_expansion) s.β)]

theorem exists_uniform_abs_transform_bound {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {s : DerivationEmbeddingInvariance prime_measure_index ρ κ}
    (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : ∃ C, ∀ W : PositiveUnitWeights, |f (s.transform_theta_relations W.exists_ball_eventually_regular)| ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_uniform_transform_bound hs
  choose c hc using hs.2
  have low : ∀ W : PositiveUnitWeights, ∑ j, s.β (c j) ≤ f (s.transform_theta_relations W.exists_ball_eventually_regular) := fun W => by
    classical
    have hx : ∀ j, (W.exists_ball_eventually_regular (s.x (c j))).EventualResidueModel := fun j => W.eventual_residue_model_ball (hs.1 (c j))
    refine (hf.exists_bihomogeneous_coordinates.diag (fun j => W.exists_ball_eventually_regular (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.exists_bihomogeneous_coordinates.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.normalized_gap_basis_transform hs)
      (normalized_gap_basis_of_forall hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, DerivationEmbeddingInvariance.transform_theta_relations, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra eva_108
        exact hq (by simp [eva_108])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.normalized_gap_basis_transform hs)).trans ((hC W).trans (le_max_left _ _))

theorem tendsto_transformed_theta_family {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → PositiveUnitWeights) : WeightedThetaConvergence 𝒰 W f fun s => exists_pointwise_ultrafilter_limit 𝒰 fun i => f (s.transform_theta_relations (W i).exists_ball_eventually_regular) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.exists_uniform_abs_transform_bound hf hs
    exact tendsto_ultrafilter_of_bounded_1 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end ConfigurationMeasureData

end Ari_102
