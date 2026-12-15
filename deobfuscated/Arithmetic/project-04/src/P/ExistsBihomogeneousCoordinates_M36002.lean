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

theorem eventual_residue_model_ball {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : (W.exists_ball_eventually_regular x).EventualResidueModel := let ⟨_, h⟩ := h; ⟨_, W.finite_filtration_bi_union h⟩

theorem normalized_gap_basis_transform [DecidableEq ρ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (h : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    (s.transform_theta_relations W.exists_ball_eventually_regular).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := ⟨fun i => W.eventual_residue_model_ball (h.1 i), h.2⟩

theorem balanced_indices_under_theta_transform (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ') :
    (s.bal_100 u s').transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).bal_100 u (s'.transform_theta_relations W.exists_ball_eventually_regular) := by
  simp only [DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.transform_theta_relations, DerivationEmbeddingInvariance.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem regular_ball_distance_bound (x x' : configuration_space prime_measure_index) (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).transform_theta_relations W.exists_ball_eventually_regular = DerivationEmbeddingInvariance.exi_114 (W.exists_ball_eventually_regular x) (W.exists_ball_eventually_regular x') ϑ := by
  simp only [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.transform_theta_relations, apply_ite W.exists_ball_eventually_regular]

theorem transform_scale_eval (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.eval_weighted_homogeneous_scale ξ).transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).eval_weighted_homogeneous_scale ξ := by
  simp only [DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, DerivationEmbeddingInvariance.transform_theta_relations, W.regular_map_weighted_scale hξ]

theorem transform_theta_eq [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel)
    {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : admissible_permutation g) : ∃ g', admissible_permutation g' ∧
      (s.transform_theta_relations (configuration_space.move g)).transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).transform_theta_relations (configuration_space.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := configuration_space.exists_common_number_field_extension s.x hs.1
  obtain ⟨g', hg', e⟩ := W.extend_algebraically_independent_coordinates (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [DerivationEmbeddingInvariance.transform_theta_relations, fun i => e _ ((hI' i).finite_left_continuous_filtration_mono Finset.subset_union_right)]

theorem transform_theta_comp {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {I I' : Finset prime_measure_index} {x' : configuration_space prime_measure_index} (hs : s.power_series_evaluation_condition I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') :
    (s.transform_theta_relations fun x => x.add x').transform_theta_relations W.exists_ball_eventually_regular = (s.transform_theta_relations W.exists_ball_eventually_regular).transform_theta_relations fun x => x.add (W.exists_ball_eventually_regular x') := by
  simp only [DerivationEmbeddingInvariance.transform_theta_relations, fun i => W.regular_map_add (hs i) hx' hd]
end PositiveUnitWeights

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space prime_measure_index → Prop}

private theorem normalized_gap_basis_sum_1 {s : DerivationEmbeddingInvariance prime_measure_index ρ κ} {s' : DerivationEmbeddingInvariance prime_measure_index ρ' κ'} (h : s.theta_value_entry_nonvanishing Q) (h' : s'.theta_value_entry_nonvanishing Q) :
    (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

private theorem normalized_gap_basis_of_forall {x : ρ → configuration_space prime_measure_index} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).theta_value_entry_nonvanishing Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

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
    refine tendsto_nhds_unique ((lim.tendsto _ (normalized_gap_basis_sum_1 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [DerivationEmbeddingInvariance.pol_100, PositiveUnitWeights.balanced_indices_under_theta_transform]
    exact h.add _ _ ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (normalized_gap_basis_of_forall hx β)).congr fun i => h.diag _ β fun j => (W i).eventual_residue_model_ball (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' wed_100 hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs') e e' wed_100 fun k k' hk =>
      ⟨congrArg (W i).exists_ball_eventually_regular (hq k k' hk).1, (hq k k' hk).2⟩
  exi_200 s u s' hs hs' hb := lim.le (normalized_gap_basis_sum_1 hs hs') hb fun i => by
    have valid := (W i).normalized_gap_basis_transform hb
    rw [PositiveUnitWeights.balanced_indices_under_theta_transform] at valid
    rw [DerivationEmbeddingInvariance.pol_100, PositiveUnitWeights.balanced_indices_under_theta_transform, PositiveUnitWeights.balanced_indices_under_theta_transform]
    exact h.exi_200 _ u _ ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).transform_theta_eq hs hg
    rw [e, h.move _ g' ((W i).normalized_gap_basis_transform hs) hg']
  context s A A' x' hs on hx' finset_condition_4 hd := lim.eq ⟨fun k => ⟨_, (on k).add finset_condition_4 hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).transform_theta_comp on finset_condition_4 hd]
    exact h.context _ _ _ _ ((W i).normalized_gap_basis_transform hs) (fun k => (W i).finite_filtration_bi_union (on k)) ((W i).eventual_residue_model_ball hx')
      ((W i).finite_filtration_bi_union finset_condition_4) ((W i).disjoint_singleton_of_level_ne hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.reweight_theta_relations fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).normalized_gap_basis_transform hs))
    ((lim.tendsto s hs).add_const _)

theorem eval_weighted_homogeneous_scale {Δ : ℕ → prime_measure_space_type prime_measure_index} (h : IntegralProjectiveFamily configuration_space.EventualResidueModel f Δ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : f' (s.eval_weighted_homogeneous_scale ξ) = ξ * f' s := by
  have valid : (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := ⟨fun k => eventual_residue_model_closure.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).transform_scale_eval s hξ]
  exact h.scale _ ξ hξ ((W i).normalized_gap_basis_transform hs)

theorem convex_on_reweight {Δ : ℕ → prime_measure_space_type prime_measure_index} (h : IntegralProjectiveFamily configuration_space.EventualResidueModel f Δ) (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) :
    ConvexOn ℝ Set.univ fun β => f' (s.reweight_theta_relations β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.reweight_theta_relations _) hs)
    (((lim.tendsto (s.reweight_theta_relations β) hs).const_smul a).add ((lim.tendsto (s.reweight_theta_relations β') hs).const_smul b))
    fun i => (h.convex _ ((W i).normalized_gap_basis_transform hs)).2 trivial trivial ha hb hab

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
  refine ⟨differentiable_at_jacobian_det s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have exists_eval_growth_lipschitz := jacobian_difference_le_sum_dist P.rep.mass hs.2 (fun i => P.F (W.exists_ball_eventually_regular (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.exists_ball_eventually_regular (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.projection_coloring_eq eventual_residue_model_closure P.model (W.eventual_residue_model_ball (hs.1 i))).2.trans (W.norm_eventual_regular_eq (hs.1 i))
  rw [← P.rep.deg _ (W.normalized_gap_basis_transform hs), theta_functional_eq]
  simp only [norm] at exists_eval_growth_lipschitz
  exact sub_le_iff_le_add'.1 (le_of_abs_le exists_eval_growth_lipschitz)

theorem exists_uniform_abs_transform_bound {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {s : DerivationEmbeddingInvariance prime_measure_index ρ κ}
    (hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel) : ∃ C, ∀ W : PositiveUnitWeights, |f (s.transform_theta_relations W.exists_ball_eventually_regular)| ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_uniform_transform_bound hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.exists_bihomogeneous_coordinates.normalized_gap_basis_sum _ c (W.normalized_gap_basis_transform hs) hc)
    ((hf.le _ (W.normalized_gap_basis_transform hs)).trans (hC W))⟩

theorem tendsto_transformed_theta_family {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → PositiveUnitWeights) : WeightedThetaConvergence 𝒰 W f fun s => exists_pointwise_ultrafilter_limit 𝒰 fun i => f (s.transform_theta_relations (W i).exists_ball_eventually_regular) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.exists_uniform_abs_transform_bound hf hs
    tendsto_ultrafilter_of_bounded_1 𝒰 (.of_forall fun i => hC (W i))
end ConfigurationMeasureData

end Ari_102
