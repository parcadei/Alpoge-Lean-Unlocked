module

public import P.Full_M02596
import P.ExistsBihomogeneousCoordinates_M36002
import P.FiltrationMeasureSum_M16148
import P.ExistsAuxiliaryInteger_M60369
import P.PlaneMeasureUpperRectangle_M00392

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

private theorem dist_cone_sum_double {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, MetricCone.dist_smul_smul, dist_comm, mid, dist_interpolate_1 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) (W : ℕ → PositiveUnitWeights) (𝒰 : Ultrafilter ℕ)
theorem exists_prime_measure_sequence : ∃ J Δ, P.prime_measure_sequence_condition W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => exists_pointwise_ultrafilter_limit 𝒰 fun i => P.Δ ℓ (s.transform_theta_relations (W i).exists_ball_eventually_regular), fun s hs =>
    ⟨(P.tendsto_transformed_theta_family P.model.combine_projector_height_bounds 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.tendsto_transformed_theta_family (P.model.dominated_functional_of_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem theta_level_addition (W : PositiveUnitWeights) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    Mri_100.theta_add_two_smul (P.F (W.exists_ball_eventually_regular x)) (P.F (W.exists_ball_eventually_regular x')) = W.exists_computable_theta_level (Mri_100.theta_add_two_smul (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weighted_reindex_eval, W.weighted_reindex_eval, PositiveUnitWeights.exists_computable_theta_level]
  exact P.filtration_measure_sum (I := I ∪ I') (hI.finite_left_continuous_filtration_mono Finset.subset_union_left) (hI'.finite_left_continuous_filtration_mono Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem exists_planar_distance_representation (hW : PositiveUnitWeights.InvariantPairApproximation W) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂Mri_100.theta_add_two_smul (P.F ((W i).exists_ball_eventually_regular x)) (P.F ((W i).exists_ball_eventually_regular x'))) atTop
          (𝓝 (∫ z, f z ∂plane_measure p q r)) := by
  have h2 : MemLp id 2 (Mri_100.theta_add_two_smul (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨Mri_100.fst_mem_lp_two _ _, Mri_100.mem_lp_snd _ _⟩
  have h0 : ∫ z, z ∂Mri_100.theta_add_two_smul (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx).1]
    nth_rw 2 [(P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx).1]
    rw [← (P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx').1, Mri_100.eq_integral_fst _ (P.F x'), Mri_100.integral_snd_eq (P.F x),
      ← integral_pair (Mri_100.integrable_fst_joint_measure _ _) (Mri_100.integrable_snd_1 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.exists_second_moment_factorization _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (Mri_100.fst_mem_lp_two (P.F x) (P.F x')).integrable_sq
    have sq₂ := (Mri_100.mem_lp_snd (P.F x) (P.F x')).integrable_sq
    have theta_coordinate_value_pow_four_transform := (Mri_100.integrable_coordinate_product (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub theta_coordinate_value_pow_four_transform
    rw [Mri_100.frame_dist_sq_eq_integral]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ theta_coordinate_value_pow_four_transform, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.theta_level_addition _ hx hx', integral_plane_measure p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (hl : P.prime_measure_sequence_condition W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : PositiveUnitWeights.InvariantPairApproximation W)
include hl h𝒰 hW

private theorem prime_measure_sequence_condition.exi_114 {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_planar_distance_representation hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have exists_large_parameter_threshold := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [plane_integral_eq_threshold hd] at exists_large_parameter_threshold
  have valid : (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) exists_large_parameter_threshold
  rw [(W i).regular_ball_distance_bound]
  exact P.rep.dyadic_valuation_eq eventual_residue_model_closure P.model ((W i).eventual_residue_model_ball hx) ((W i).eventual_residue_model_ball hx') ϑ

theorem prime_measure_sequence_condition.is_model_iff_integral_projective_family : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ :=
  have lim : WeightedThetaConvergence 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { exists_bihomogeneous_coordinates := lim.exists_bihomogeneous_coordinates P.model.exists_bihomogeneous_coordinates
    prime_family_compatible_of_local := lim.prime_family_compatible_of_local P.model.prime_family_compatible_of_local fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).normalized_gap_basis_transform hs) ((W i).normalized_gap_basis_transform hs')
    scale := fun s _ hξ hs => lim.eval_weighted_homogeneous_scale P.model s hξ hs
    convex := fun s hs => lim.convex_on_reweight P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_eq_configuration_dist eventual_residue_model_closure P.model hx hx' hc]
      exact hl.exi_114 h𝒰 hW hx hx' ϑ }
variable {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)
include r

private theorem prime_measure_sequence_condition.finite_rank_measure_comparison {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x : configuration_space prime_measure_index // x.EventualResidueModel} × ℝ) ι) :
    Tendsto (fun i => Fin_101.eta_100 (M := P.M) (w.eval (configuration_slice configuration_space.EventualResidueModel fun x => P.F ((W i).exists_ball_eventually_regular x)))) 𝒰
      (𝓝 (Fin_101.eta_100 (M := M) (w.eval (configuration_slice configuration_space.EventualResidueModel F)))) := by
  refine r.finite_rank_measure_comparison eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) _ configuration_space.EventualResidueModel (fun _ h => h) eventual_residue_model_closure.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).homogeneous_linear_eval_zero, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).normalized_gap_basis_transform hs), theta_functional_eq, theta_functional_eq]
  rfl

private theorem prime_measure_sequence_condition.plane_distance_and_measure {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ Mri_100.theta_add_two_smul (F x) (F x') = plane_measure p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_planar_distance_representation hW hx hx'
  refine ⟨p, q, s, hd, quadrant_measure_limit (l := 𝒰)
    (fun i => Mri_100.theta_add_two_smul (P.F ((W i).exists_ball_eventually_regular x)) (P.F ((W i).exists_ball_eventually_regular x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [Mri_100.measure_upper_rectangle_eq_inf]
    have word := hl.finite_rank_measure_comparison h𝒰 hW r ((SubmoduleExpr.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [SubmoduleExpr.eval, configuration_slice] at word
    exact word
  · have scaled_span_pow_mul_mem : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf scaled_span_pow_mul_mem).mono_left h𝒰

theorem prime_measure_sequence_condition.galois_family_estimate {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.plane_distance_and_measure h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, Mri_100.frame_dist_sq_eq_integral, law, plane_measure_variance_difference]
theorem prime_measure_sequence_condition.exists_invertible_matrix_of_composition (x x' : configuration_space prime_measure_index) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) : ∃ p q r, ∀ a b,
    Fin_101.eta_100 (M := M) ((F x).step a ⊓ (F x').step b) = local_factor p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.plane_distance_and_measure h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← plane_measure_upper_rectangle, ← law, Mri_100.measure_upper_rectangle_eq_inf]; rfl⟩
theorem prime_measure_sequence_condition.witt_filtration_finset_prod : configuration_measure_condition_1 configuration_space.EventualResidueModel F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_configuration_slice_representation hS
  obtain ⟨w', rfl, finset_condition_4⟩ := exists_configuration_slice_representation hT
  obtain ⟨v, wed_100⟩ := w.submodule_eq_span_tensors w'
  have step : ∀ i {A : Finset prime_measure_index} (x : configuration_space prime_measure_index) (a : ℝ), x.EventualResidueModel → x.FiniteLeftContinuousFiltration A →
      (P.F ((W i).exists_ball_eventually_regular x)).step a ∈ configuration_subspaces configuration_space.EventualResidueModel P.F ((W i).extract_weighted_indices A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).eventual_residue_model_ball hx, (W i).finite_filtration_bi_union hA, rfl⟩
  have lim := hl.finite_rank_measure_comparison h𝒰 hW r v
  rw [wed_100 M.toint_102] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.finite_rank_measure_comparison h𝒰 hW r w).mul (hl.finite_rank_measure_comparison h𝒰 hW r w'))
  rw [wed_100 P.M.toint_102]
  exact P.prod _ _ ((W i).disjoint_singleton_of_level_ne hd) _ _ (on _ _ _ (step i)) (finset_condition_4 _ _ _ (step i))

private theorem prime_measure_sequence_condition.add_of_eventual_residue_model {y x x' : configuration_space prime_measure_index} (hy : y.EventualResidueModel) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : configuration_space prime_measure_index}, z.EventualResidueModel → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.weighted_scale_eval eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) hz two_ne_zero,
        ← P.rep.weighted_scale_eval eventual_residue_model_closure P.model hz two_ne_zero]
      exact hl.galois_family_estimate h𝒰 hW r hy (eventual_residue_model_closure.scale hz (by norm_num))
  refine cone_sum_unique ?_ ?_
  · rw [double hx, h, dist_cone_sum_double, hl.galois_family_estimate h𝒰 hW r hx hx']
  · rw [double hx', h, binary_sum_comm, dist_cone_sum_double, hl.galois_family_estimate h𝒰 hW r hx hx', dist_comm]

theorem prime_measure_sequence_condition.add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.add_of_eventual_residue_model h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem prime_measure_sequence_condition.lift (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.local_test_iff_exists_nearby_root, MetricCone.nnreal_zero_smul, zero_box_add_1]
  have top : (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).EventualResidueModel := ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩
  rw [← r.weighted_scale_eval eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) top ne]
  refine hl.add_of_eventual_residue_model h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (eventual_residue_model_closure.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.weighted_scale_eval eventual_residue_model_closure P.model top ne, P.lift ϱ I x hx]
theorem prime_measure_sequence_condition.dist_lift_eq (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.galois_family_estimate h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.dist_lift_eq ϱ I x x' hx hx').trans (hl.galois_family_estimate h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end ConfigurationMeasureData

end Ari_102
