module
public import P.ExistsBihomogeneousCoordinates_M38429

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixIndex
open configuration_space MetricCone

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : DerivationEmbeddingInvariance N ρ κ}

theorem configuration_measure_up_le (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (on : s.power_series_evaluation_condition I) (η : ℝ≥0) :
    configuration_measure m.F (up η I s) ≤ configuration_measure m.F s := by
  rw [theta_functional_eq, theta_functional_eq]
  simp only [up, DerivationEmbeddingInvariance.transform_theta_relations, fun i => m.map_lift_configuration (hs.1 i) (on i) η]
  refine (jacobian_det_projection_bound m.mass hs.2 _ _ _).trans_eq ?_
  simp [Mri_100.residue_weight_eq_succ, (m.rep.projection_coloring_eq configuration_chain_closed m.is_model_iff_integral_projective_family (chain_of_power_series_evaluation (I := I) le_rfl)).1]

structure StableLiftFamily (h_loc_3802 : ℝ) (I : Finset N) {κ : Type} (x : κ → configuration_space N) : Prop where
  nonneg : 0 ≤ h_loc_3802
  on : ∀ i, (x i).FiniteLeftContinuousFiltration I
  chain : ∀ ϱ, h_loc_3802 ≤ ϱ → ∀ i, ((x i).lift ϱ I).ProjectiveKobayashiChain

theorem exists_stable_lift_family {κ : Type} [Finite κ] {x : κ → configuration_space N} (on : ∀ i, (x i).FiniteLeftContinuousFiltration I) :
    ∃ h_loc_3802, StableLiftFamily h_loc_3802 I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).eventually_lift_projective_chain)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ h_loc_1054 => ha ϱ ((le_max_left _ _).trans h_loc_1054)⟩

theorem configuration_measure_antitone_on {h_loc_3802 : ℝ} (h : StableLiftFamily h_loc_3802 I s.x) (wed_100 : integer_matrix_condition_4 s.v) :
    AntitoneOn (fun ϱ => configuration_measure m.F (up ϱ I s)) (Set.Ici h_loc_3802) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, DerivationEmbeddingInvariance.transform_theta_relations, (h.on _).lift_lift_1, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact configuration_measure_up_le m (s := up a I s) ⟨h.chain a ha, wed_100⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : prime_measure_space_type N}

theorem exists_uniform_norm_imaginary_bounds (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) {h_loc_3802 : ℝ} (h : StableLiftFamily h_loc_3802 I s.x)
    (wed_100 : integer_matrix_condition_4 s.v) :
    ∃ a b, ∀ ϱ, h_loc_3802 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using wed_100
  refine ⟨∑ j, s.β (c j), configuration_measure m.F (up h_loc_3802 I s), fun ϱ h_loc_1054 => ?_⟩
  have com_102 : (up ϱ I s).theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain := ⟨h.chain ϱ h_loc_1054, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.exists_bihomogeneous_coordinates.normalized_gap_basis_sum _ c com_102 hc, (hf.le _ com_102).trans
    (configuration_measure_antitone_on m h (fun j => ⟨c j, hc j⟩) le_rfl h_loc_1054 h_loc_1054)⟩

theorem theta_residue_convergence (m : NormalizedMeasureModel N) :
    ThetaResidueConvergence atTop (configuration_measure m.F) (prime_filter_transform atTop (configuration_measure m.F)) := by
  refine tendsto_power_series_lift le_rfl m.is_model_iff_integral_projective_family.exists_bihomogeneous_coordinates fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨h_loc_3802, h⟩ := exists_stable_lift_family (I := I) on
  obtain ⟨a, _, hab⟩ := exists_uniform_norm_imaginary_bounds m.is_model_iff_integral_projective_family.combine_projector_height_bounds h hs.2
  let g := fun ϱ => configuration_measure m.F (up (max ϱ h_loc_3802) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => configuration_measure_antitone_on m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054
  simp [g, max_eq_left h_loc_1054]

theorem theta_residue_convergence_limit (hf : DominatedFunctional configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    ThetaResidueConvergence 𝒰 f (prime_filter_transform 𝒰 f) := by
  refine tendsto_power_series_lift h𝒰 hf.exists_bihomogeneous_coordinates fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨h_loc_3802, h⟩ := exists_stable_lift_family (I := I) on
  obtain ⟨a, b, hab⟩ := exists_uniform_norm_imaginary_bounds hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop h_loc_3802).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace ThetaResidueConvergence
variable {J J' : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N} (lim : ThetaResidueConvergence atTop J J')
  (h : IntegralProjectiveFamily configuration_space.ProjectiveKobayashiChain J Δ)
include lim h

theorem eval_weighted_homogeneous_scale {ξ : ℝ} (hξ : 0 < ξ) (hs : s.theta_value_entry_nonvanishing EventualResidueModel) : J' (s.eval_weighted_homogeneous_scale ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  have hs' : (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing EventualResidueModel := ⟨fun i => eventual_residue_model_closure.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.eval_weighted_homogeneous_scale ξ) = (up ϱ I s).eval_weighted_homogeneous_scale ξ := fun ϱ => by
    simp only [up, DerivationEmbeddingInvariance.transform_theta_relations, DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, eval_scale_lift hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).eval_weighted_homogeneous_scale hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [eventually_linear_independent_fields hs on] with ϱ wed_100
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ wed_100]

theorem convex_on_reweight (hs : s.theta_value_entry_nonvanishing EventualResidueModel) : ConvexOn ℝ Set.univ fun β => J' (s.reweight_theta_relations β) := by
  obtain ⟨I, on⟩ := polynomial_subalgebra_restriction hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.reweight_theta_relations β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [eventually_linear_independent_fields hs on] with ϱ wed_100
  exact (h.convex (up ϱ I s) wed_100).2 trivial trivial ha hb hab

theorem exi_114 {x x' : configuration_space N} (hc : agree_on_finset I x x') (ϑ : ℝ) :
    J' (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_dist I x x') ϑ := by
  have t := lim.tendsto (normalized_gap_basis_of_mem ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (kernel_evaluation_conditions hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.eventually_lift_projective_chain, hc.2.1.eventually_lift_projective_chain, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [lift_preserves_trace_bound, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end ThetaResidueConvergence

theorem configuration_measure_limit (m : NormalizedMeasureModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IntegralProjectiveFamily EventualResidueModel (prime_filter_transform atTop (configuration_measure m.F)) fun ℓ => prime_filter_transform 𝒰 (m.Δ ℓ) :=
  have lim := theta_residue_convergence m
  { exists_bihomogeneous_coordinates := lim.exists_bihomogeneous_coordinates le_rfl m.is_model_iff_integral_projective_family.exists_bihomogeneous_coordinates
    prime_family_compatible_of_local := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : ThetaResidueConvergence 𝒰 _ _).prime_family_compatible_of_local h𝒰 m.prime_family_compatible_of_local
      fun _ hℓ => theta_residue_convergence_limit (m.is_model_iff_integral_projective_family.dominated_functional_of_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.invariant_of_normalized_gap_basis le_rfl fun t => m.is_model_iff_integral_projective_family.unit t i q hq
    scale := fun _ _ => lim.eval_weighted_homogeneous_scale m.is_model_iff_integral_projective_family
    convex := fun _ => lim.convex_on_reweight m.is_model_iff_integral_projective_family
    pair := fun _ _ _ ϑ _ _ hc => lim.exi_114 m.is_model_iff_integral_projective_family hc ϑ }

end Ari_102.FiniteMatrixIndex
