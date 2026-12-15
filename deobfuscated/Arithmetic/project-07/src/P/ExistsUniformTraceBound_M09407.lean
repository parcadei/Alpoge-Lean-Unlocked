module

public import P.ExistsBihomogeneousCoordinates_M38429

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixIndex
open configuration_space MetricCone

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : DerivationEmbeddingInvariance N ρ κ}

theorem configuration_measure_up_le (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (on : s.power_series_evaluation_condition I) (η : ℝ≥0) :
    configuration_measure m.F (up η I s) ≤ configuration_measure m.F s := by
  have mean := (m.rep.projection_coloring_eq configuration_chain_closed m.is_model_iff_integral_projective_family (chain_of_power_series_evaluation (I := I) le_rfl)).1
  have h_loc_13151 := monotone_scaled_jacobian m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [MetricCone.nnreal_zero_smul, zero_box_add_1, ← fun i => m.map_lift_configuration (hs.1 i) (on i)] at h_loc_13151
  rwa [theta_functional_eq, theta_functional_eq]

structure StableLiftFamily (h_loc_3802 : ℝ) (I : Finset N) {κ : Type} (x : κ → configuration_space N) : Prop where
  nonneg : 0 ≤ h_loc_3802
  on : ∀ i, (x i).FiniteLeftContinuousFiltration I
  chain : ∀ ϱ, h_loc_3802 ≤ ϱ → ∀ i, ((x i).lift ϱ I).ProjectiveKobayashiChain

theorem exists_stable_lift_family {κ : Type} [Finite κ] {x : κ → configuration_space N} (on : ∀ i, (x i).FiniteLeftContinuousFiltration I) : ∃ h_loc_3802, StableLiftFamily h_loc_3802 I x :=
  let ⟨h_loc_3802, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).eventually_lift_projective_chain))
  ⟨h_loc_3802, (h h_loc_3802 le_rfl).1, on, fun ϱ h_loc_1054 => (h ϱ h_loc_1054).2⟩

theorem configuration_measure_antitone_on {h_loc_3802 : ℝ} (h : StableLiftFamily h_loc_3802 I s.x) (wed_100 : integer_matrix_condition_4 s.v) :
    AntitoneOn (fun ϱ => configuration_measure m.F (up ϱ I s)) (Set.Ici h_loc_3802) := fun ϱ h_loc_1054 σ _ le => by
  have h_loc_13151 := configuration_measure_up_le m (s := up ϱ I s) ⟨h.chain ϱ h_loc_1054, wed_100⟩ (fun i => (h.on i).lift (h.nonneg.trans h_loc_1054))
    (σ - ϱ).toNNReal
  simpa only [DerivationEmbeddingInvariance.transform_theta_relations, fun i => (h.on i).lift_lift_1, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using h_loc_13151

variable {m} {f : prime_measure_space_type N}

theorem exists_uniform_norm_imaginary_bounds (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) {h_loc_3802 : ℝ} (h : StableLiftFamily h_loc_3802 I s.x) (wed_100 : integer_matrix_condition_4 s.v) :
    ∃ a b, ∀ ϱ, h_loc_3802 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id wed_100
  refine ⟨∑ j, s.β (c j), configuration_measure m.F (up h_loc_3802 I s), fun ϱ h_loc_1054 => ?_⟩
  have valid : (up ϱ I s).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain := ⟨h.chain ϱ h_loc_1054, wed_100⟩
  exact ⟨hf.exists_bihomogeneous_coordinates.normalized_gap_basis_sum _ c valid hc,
    (hf.le _ valid).trans (configuration_measure_antitone_on m h wed_100 Set.self_mem_Ici h_loc_1054 h_loc_1054)⟩

theorem theta_residue_convergence (m : NormalizedMeasureModel N) : ThetaResidueConvergence atTop (configuration_measure m.F) (prime_filter_transform atTop (configuration_measure m.F)) := by
  refine tendsto_power_series_lift le_rfl m.is_model_iff_integral_projective_family.exists_bihomogeneous_coordinates fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_loc_3802, h⟩ := exists_stable_lift_family on
  obtain ⟨a, b, absolute_value_extension_estimate⟩ := exists_uniform_norm_imaginary_bounds m.is_model_iff_integral_projective_family.combine_projector_height_bounds h hs.2
  have anti : Antitone fun ϱ => configuration_measure m.F (up (max ϱ h_loc_3802) I s) := fun ϱ σ le =>
    configuration_measure_antitone_on m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (absolute_value_extension_estimate _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054
    rw [max_eq_left h_loc_1054]

theorem theta_residue_convergence_limit (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    ThetaResidueConvergence 𝒰 f (prime_filter_transform 𝒰 f) := by
  refine tendsto_power_series_lift h𝒰 hf.exists_bihomogeneous_coordinates fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_loc_3802, h⟩ := exists_stable_lift_family on
  obtain ⟨a, b, absolute_value_extension_estimate⟩ := exists_uniform_norm_imaginary_bounds hf h hs.2
  exact ⟨_, tendsto_ultrafilter_of_bounded_1 𝒰 (h𝒰 ((eventually_ge_atTop h_loc_3802).mono fun ϱ h_loc_1054 =>
    abs_le_max_abs_abs (absolute_value_extension_estimate ϱ h_loc_1054).1 (absolute_value_extension_estimate ϱ h_loc_1054).2))⟩

namespace ThetaResidueConvergence
variable {J J' : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N} (lim : ThetaResidueConvergence atTop J J') (h : IntegralProjectiveFamily configuration_space.ProjectiveKobayashiChain J Δ)
include lim h

theorem eval_weighted_homogeneous_scale {ξ : ℝ} (hξ : 0 < ξ) (hs : s.theta_value_entry_nonvanishing EventualResidueModel) : J' (s.eval_weighted_homogeneous_scale ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  have nonproportional_of_distinct_unit_residues := (lim.tendsto (s := s.eval_weighted_homogeneous_scale ξ) ⟨fun i => eventual_residue_model_closure.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).eval_weighted_homogeneous_scale hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (nonproportional_of_distinct_unit_residues.congr' ((eventually_linear_independent_fields hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, DerivationEmbeddingInvariance.transform_theta_relations, eval_scale_lift hξ]

theorem convex_on_reweight (hs : s.theta_value_entry_nonvanishing EventualResidueModel) : ConvexOn ℝ Set.univ fun β => J' (s.reweight_theta_relations β) := by
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  have is_term_eval_section := fun β => lim.tendsto (s := s.reweight_theta_relations β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (is_term_eval_section _) (((is_term_eval_section β).const_smul a).add ((is_term_eval_section β').const_smul b))
    ((eventually_linear_independent_fields hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem exi_114 {x x' : configuration_space N} (hc : agree_on_finset I x x') (ϑ : ℝ) :
    J' (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_dist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (normalized_gap_basis_of_mem ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (kernel_evaluation_conditions hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.eventually_lift_projective_chain, hc.2.1.eventually_lift_projective_chain, eventually_ge_atTop 0] with ϱ ch ch' h_loc_1054
  rw [lift_preserves_trace_bound, h.pair I _ _ ϑ ch ch' (hc.lift h_loc_1054).1, (hc.lift h_loc_1054).2]
end ThetaResidueConvergence

theorem configuration_measure_limit (m : NormalizedMeasureModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IntegralProjectiveFamily EventualResidueModel (prime_filter_transform atTop (configuration_measure m.F)) fun ℓ => prime_filter_transform 𝒰 (m.Δ ℓ) :=
  have lim := theta_residue_convergence m
  have h_loc_4596 : ThetaResidueConvergence 𝒰 (configuration_measure m.F) (prime_filter_transform atTop (configuration_measure m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { exists_bihomogeneous_coordinates := lim.exists_bihomogeneous_coordinates le_rfl m.is_model_iff_integral_projective_family.exists_bihomogeneous_coordinates
    prime_family_compatible_of_local := h_loc_4596.prime_family_compatible_of_local h𝒰 m.prime_family_compatible_of_local fun _ hℓ => theta_residue_convergence_limit (m.is_model_iff_integral_projective_family.dominated_functional_of_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.invariant_of_normalized_gap_basis le_rfl fun s => m.is_model_iff_integral_projective_family.unit s i q hq
    scale := fun _ _ hξ hs => lim.eval_weighted_homogeneous_scale m.is_model_iff_integral_projective_family hξ hs
    convex := fun _ hs => lim.convex_on_reweight m.is_model_iff_integral_projective_family hs
    pair := fun _ _ _ ϑ _ _ hc => lim.exi_114 m.is_model_iff_integral_projective_family hc ϑ }

end Ari_102.FiniteMatrixIndex
