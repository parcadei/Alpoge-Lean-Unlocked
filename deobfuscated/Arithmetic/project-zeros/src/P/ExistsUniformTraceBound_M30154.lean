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

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) (W : ℕ → PositiveUnitWeights) (𝒰 : Ultrafilter ℕ)
theorem exists_prime_measure_sequence : ∃ J Δ, P.prime_measure_sequence_condition W 𝒰 J Δ :=
  ⟨fun s => exists_pointwise_ultrafilter_limit 𝒰 fun i => P.J (s.transform_theta_relations (W i).exists_ball_eventually_regular), fun ℓ => fun s => exists_pointwise_ultrafilter_limit 𝒰 fun i => P.Δ ℓ (s.transform_theta_relations (W i).exists_ball_eventually_regular),
    fun s hs => ⟨(P.tendsto_transformed_theta_family P.model.combine_projector_height_bounds 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.tendsto_transformed_theta_family (P.model.dominated_functional_of_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem theta_level_addition (W : PositiveUnitWeights) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    Mri_100.theta_add_two_smul (P.F (W.exists_ball_eventually_regular x)) (P.F (W.exists_ball_eventually_regular x')) = W.exists_computable_theta_level (Mri_100.theta_add_two_smul (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weighted_reindex_eval, W.weighted_reindex_eval]
  exact P.filtration_measure_sum (hI.finite_left_continuous_filtration_mono Finset.subset_union_left) (hI'.finite_left_continuous_filtration_mono Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem normalized_gap_basis_bound_1 {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel :=
  ⟨fun b => by cases b <;> simpa [DerivationEmbeddingInvariance.exi_114], fun _ => ⟨true, fun _ => by simp [DerivationEmbeddingInvariance.exi_114]⟩⟩

variable {W} in
private theorem exists_planar_distance_representation (hW : PositiveUnitWeights.InvariantPairApproximation W) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂Mri_100.theta_add_two_smul (P.F ((W i).exists_ball_eventually_regular x)) (P.F ((W i).exists_ball_eventually_regular x'))) atTop
          (𝓝 (∫ z, f z ∂plane_measure p q r)) := by
  set μ := Mri_100.theta_add_two_smul (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨Mri_100.fst_mem_lp_two _ _, Mri_100.mem_lp_snd _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx).1, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, ← Mri_100.map_fst_joint_measure _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have dot_product_singleton_words : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx').1, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, ← Mri_100.coupling_snd_marginal (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have ite_101 := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.exists_second_moment_factorization μ h2 (Prod.ext ((fst_integral ite_101).trans m1) ((snd_integral ite_101).trans dot_product_singleton_words))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := Mri_100.fst_mem_lp_two (P.F x) (P.F x')
    have f2 := Mri_100.mem_lp_snd (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [Mri_100.frame_dist_sq_eq_integral, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.theta_level_addition _ hx hx', integral_plane_measure p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (hl : P.prime_measure_sequence_condition W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : PositiveUnitWeights.InvariantPairApproximation W)
include hl h𝒰 hW

private theorem prime_measure_sequence_condition.exi_114 {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (ϑ : ℝ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_planar_distance_representation hW hx hx'
  have scaled_span_pow_mul_mem : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (normalized_gap_basis_bound_1 hx hx' ϑ)).1
  simp only [PositiveUnitWeights.regular_ball_distance_bound, P.rep.dyadic_valuation_eq eventual_residue_model_closure P.model ((W _).eventual_residue_model_ball hx) ((W _).eventual_residue_model_ball hx')] at t
  rw [← plane_integral_eq_threshold hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) scaled_span_pow_mul_mem).mono_left h𝒰).const_add ϑ)

theorem prime_measure_sequence_condition.is_model_iff_integral_projective_family : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ := by
  have h_le_3982 : WeightedThetaConvergence 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨h_le_3982.exists_bihomogeneous_coordinates P.model.exists_bihomogeneous_coordinates, h_le_3982.prime_family_compatible_of_local P.model.prime_family_compatible_of_local fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => h_le_3982.eq hs' hs fun n => P.model.unit (s.transform_theta_relations (W n).exists_ball_eventually_regular) i q hq
      ((W n).normalized_gap_basis_transform hs) ((W n).normalized_gap_basis_transform hs'),
    fun s ξ hξ hs => h_le_3982.eval_weighted_homogeneous_scale P.model s hξ hs, fun s hs => h_le_3982.convex_on_reweight P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.exi_114 h𝒰 hW hx hx', P.rep.dist_eq_configuration_dist eventual_residue_model_closure P.model hx hx' hc]
variable {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)
include r

private theorem prime_measure_sequence_condition.finite_rank_measure_comparison {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x : configuration_space prime_measure_index // x.EventualResidueModel} × ℝ) ι) :
    Tendsto (fun i => Fin_101.eta_100 (M := P.M) (w.eval (configuration_slice configuration_space.EventualResidueModel fun x => P.F ((W i).exists_ball_eventually_regular x)))) 𝒰
      (𝓝 (Fin_101.eta_100 (M := M) (w.eval (configuration_slice configuration_space.EventualResidueModel F)))) :=
  r.finite_rank_measure_comparison eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) _ configuration_space.EventualResidueModel (fun _ h => h) eventual_residue_model_closure.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).exists_ball_eventually_regular x)) (fun i => by rw [(W i).homogeneous_linear_eval_zero, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).normalized_gap_basis_transform hs)).symm) w

private theorem prime_measure_sequence_condition.plane_distance_and_measure {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ Mri_100.theta_add_two_smul (F x) (F x') = plane_measure p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_planar_distance_representation hW hx hx'
  refine ⟨p, q, s, hd, quadrant_measure_limit (l := (𝒰 : Filter ℕ))
    (fun i => Mri_100.theta_add_two_smul (P.F ((W i).exists_ball_eventually_regular x)) (P.F ((W i).exists_ball_eventually_regular x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [Mri_100.measure_upper_rectangle_eq_inf]
  exact hl.finite_rank_measure_comparison h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem prime_measure_sequence_condition.galois_family_estimate {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.plane_distance_and_measure h𝒰 hW r hx hx'
  have := Mri_100.frame_dist_sq_eq_integral (F x) (F x')
  rw [e, plane_measure_variance_difference, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem prime_measure_sequence_condition.exists_invertible_matrix_of_composition (x x' : configuration_space prime_measure_index) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) : ∃ p q r, ∀ a b,
    Fin_101.eta_100 (M := M) ((F x).step a ⊓ (F x').step b) = local_factor p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.plane_distance_and_measure h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (Mri_100.measure_upper_rectangle_eq_inf (F x) (F x') a b).symm.trans (by rw [e, plane_measure_upper_rectangle])⟩
theorem prime_measure_sequence_condition.witt_filtration_finset_prod : configuration_measure_condition_1 configuration_space.EventualResidueModel F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_configuration_slice_representation hS
  obtain ⟨w', rfl, hw'⟩ := exists_configuration_slice_representation hT
  obtain ⟨v, wed_100⟩ := SubmoduleExpr.submodule_eq_span_tensors.{0} w w'
  have lim := hl.finite_rank_measure_comparison h𝒰 hW r v
  simp only [wed_100] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).disjoint_singleton_of_level_ne hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.finite_rank_measure_comparison h𝒰 hW r w).mul (hl.finite_rank_measure_comparison h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).eventual_residue_model_ball hy, (W i).finite_filtration_bi_union hyI, rfl⟩

private theorem prime_measure_sequence_condition.witt_matrix_residue_comparison {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : isi_100 (F x) = isi_100 (P.F x) :=
  (r.projection_coloring_eq eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) hx).2.trans (P.rep.projection_coloring_eq eventual_residue_model_closure P.model hx).2.symm

private theorem prime_measure_sequence_condition.add_of_eventual_residue_model {y x x' : configuration_space prime_measure_index} (hy : y.EventualResidueModel) (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : configuration_space prime_measure_index} (hz : z.EventualResidueModel) => hl.witt_matrix_residue_comparison h𝒰 hW r hz
  have h_loc_6672 : ∀ {a b : configuration_space prime_measure_index}, a.EventualResidueModel → b.EventualResidueModel → matrix_family_bilinear_form (F a) (F b) = matrix_family_bilinear_form (P.F a) (P.F b) := fun ha hb => by
    rw [matrix_family_bilinear_form, matrix_family_bilinear_form, n ha, n hb, hl.galois_family_estimate h𝒰 hW r ha hb]
  have nb : isi_100 (F x ⊞₂ F x') ^ 2 = isi_100 (P.F y) ^ 2 := by
    rw [norm_add_sq_1, h, norm_add_sq_1, n hx, n hx', h_loc_6672 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = isi_100 (P.F x') := by rw [dist_comm, dist_add_right_1]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = isi_100 (P.F x) := by rw [binary_sum_comm, dist_comm, dist_add_right_1]
  refine MetricCone.add_of_eventual_residue_model ((n hy).trans ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 nb).symm).le ?_
  rw [nb, h_loc_6672 hy hx, h_loc_6672 hy hx', h, matrix_family_bilinear_form, matrix_family_bilinear_form, e1, e2]
  linarith
theorem prime_measure_sequence_condition.add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.add_of_eventual_residue_model h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem prime_measure_sequence_condition.lift (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | h_loc_1054
  · rw [NNReal.coe_zero, hx.local_test_iff_exists_nearby_root, MetricCone.nnreal_zero_smul, zero_box_add_1]
  have hT : (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).EventualResidueModel := ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.weighted_scale_eval eventual_residue_model_closure P.model hT h_loc_1054] at e
  rw [← r.weighted_scale_eval eventual_residue_model_closure (hl.is_model_iff_integral_projective_family h𝒰 hW) hT h_loc_1054]
  exact hl.add_of_eventual_residue_model h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (eventual_residue_model_closure.scale hT (by positivity)) ⟨I, hx⟩ e
theorem prime_measure_sequence_condition.dist_lift_eq (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.galois_family_estimate h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.galois_family_estimate h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.dist_lift_eq ϱ I x x' hx hx']
end ConfigurationMeasureData

end Ari_102
