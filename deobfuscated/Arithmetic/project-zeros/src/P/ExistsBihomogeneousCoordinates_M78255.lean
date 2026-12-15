module

public import P.SubmoduleLimitModel_M24562
import P.IndependentSumMatrixEstimate_M98790
import P.StepFamilyWeightBound_M04108
import P.MemOfCoordinateExtension_M60324
import P.ExistsIterateCloseToConstant_M80932

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

theorem MetricCone.cone_sum_unique {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := Had_100.dist_midpoint_sq_le ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, MetricCone.dist_smul_smul] at cn
  have hw : w = Had_100.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, midpoint_eq_half_smul_sum, ← smul_metric_cone_box, smul_smul]
  norm_num
theorem configuration_function_condition.configuration_map_normalization {K : Type} [Field K] {M : Fin_101.{u} K} (hm : M.paired_integrals_eq_diagonal = 1)
    {Q : configuration_space N → Prop} (hQ : ConfigurationCone Q) {F : configuration_space N → M.F} (h : configuration_function_condition Q F) :
    F configuration_space.exists_bounded_local_ideal_expansion = 0 ∧ (∀ x, Q x → (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F x) = x.norm ∧
      (∀ b, Fin_101.eta_100 ((F x).step b) = matrix_scale_bound x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → configuration_space.agree_on_finset I x x' →
      matrix_family_bilinear_form (F x) (F x') = configuration_space.pairing_eq_weighted_sum I x x' ∧ dist (F x) (F x') = configuration_space.configuration_dist I x x' ∧
      ∀ ϑ, configuration_measure F (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ := by
  refine ⟨GaussSumFactorizationData.map_eq_zero_of_condition h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨GaussSumFactorizationData.independent_sum_matrix_estimate h hx hx' hc, GaussSumFactorizationData.galois_family_estimate h hx hx' hc,
      GaussSumFactorizationData.configuration_threshold_eq_add h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨GaussSumFactorizationData.projection_coloring_eq h hx hI, GaussSumFactorizationData.witt_matrix_residue_comparison h hx hI, GaussSumFactorizationData.eventually_bounded_matrix_ratio h hx hI,
    fun ξ hξ => GaussSumFactorizationData.weighted_scale_eval h hQ hx hξ⟩
private theorem lift_projective_chain_of_nonneg {I : Finset N} {x : configuration_space N} (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ}
    (h_loc_1054 : 0 ≤ ϱ) :
    (x.lift ϱ I).ProjectiveKobayashiChain := by
  refine ⟨⟨I, h.lift h_loc_1054⟩, fun t ht => ?_⟩
  simp only [configuration_space.lift, ht, ite_true, configuration_space.relative_differential_annulus_bound, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact FiniteSumIntegration_1.exceptional_inf_eq_bot
theorem NormalizedMeasureModel.map_lift_configuration (m : NormalizedMeasureModel N) {I : Finset N} {x : configuration_space N} (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ m.F x := by
  have yz := (h.exists_agreeing_integral_tuple le_rfl le_rfl).2.1
  have coordinate_exponent_2 := (h.exists_agreeing_integral_tuple ϱ.2 le_rfl).1
  rw [h.local_test_iff_exists_nearby_root] at yz coordinate_exponent_2
  exact GaussSumFactorizationData.lift_pairing_eq_smul m.normal (lift_projective_chain_of_nonneg hx h ϱ.2) hx (configuration_space.chain_of_power_series_evaluation le_rfl) coordinate_exponent_2
    (h.exists_agreeing_integral_tuple ϱ.2 le_rfl).2.1 yz fun u hu => configuration_space.translated_configuration_pairing h hu ϱ.2
theorem NormalizedMeasureModel.rep (m : NormalizedMeasureModel N) : SubmoduleLimitModel configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) m.M m.F :=
  ⟨m.mass, (configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).1, fun _ _ => rfl⟩
private theorem NormalizedMeasureModel.configuration_measure_move_invariant (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : DerivationEmbeddingInvariance N ρ κ) (g : Equiv.Perm (local_residue_space N)) (hs : ∀ i, (s.x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    configuration_measure m.F (s.transform_theta_relations (configuration_space.move g)) = configuration_measure m.F s := by
  simp only [theta_functional_eq, differentiable_at_jacobian_det, weighted_matrix_bound_1, DerivationEmbeddingInvariance.transform_theta_relations, m.move _ _ _ g hs hg]
private theorem NormalizedMeasureModel.configuration_measure_filtration_comparison (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (I I' : Finset N) (x' : configuration_space N) (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain)
    (on : s.power_series_evaluation_condition I) (hx' : x'.ProjectiveKobayashiChain) (finset_condition_4 : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    configuration_measure m.F (s.transform_theta_relations fun x => x.add x') = configuration_measure m.F s := by
  have box := GaussSumFactorizationData.step_family_weight_bound m.mass hs.2 (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _)
    (int_102.generated_sublattice_closed _) (fun i a => int_102.GeneratedSublattice.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => int_102.GeneratedSublattice.gen ⟨x', a, hx', finset_condition_4, rfl⟩) s.β
  simp only [theta_functional_eq, DerivationEmbeddingInvariance.transform_theta_relations,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) finset_condition_4 hd]
  rw [box, ((configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem NormalizedMeasureModel.exists_bihomogeneous_coordinates (m : NormalizedMeasureModel N) : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) := by
  refine ⟨configuration_measure_add m.mass _ m.F, fun x β hx => ?_, configuration_comparison m.mass _ m.F,
    configuration_balance m.mass _ m.F, fun s g hs => m.configuration_measure_move_invariant s g hs.1, m.configuration_measure_filtration_comparison,
    configuration_reweight_add m.mass _ m.F⟩
  simp only [theta_functional_eq, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, jacobian_identity_eq_sum m.mass, zero_add,
    fun j => ((configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).2.1 (x j) (hx j)).1]
theorem NormalizedMeasureModel.is_model_iff_integral_projective_family (m : NormalizedMeasureModel N) : IntegralProjectiveFamily configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) m.Δ := by
  have facts := configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal
  refine ⟨m.exists_bihomogeneous_coordinates, m.prime_family_compatible_of_local, fun s i q hq _ _ => configuration_scale_invariant m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (convex_on_difference m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (theta_functional_eq m.F (s.reweight_theta_relations β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).eval_weighted_homogeneous_scale ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [theta_functional_eq, DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, e]
  exact difference_smul m.mass hs.2 ξ _ _
theorem limit_of_functional_bounds {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (blo_104 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      SupportedStochasticMatrix v sh w ∧
      d i ≤ int_real_matrix_pairing v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ SupportedStochasticMatrix v sh w ∧ d' ≤ int_real_matrix_pairing v w := by
  refine GaussSumFactorizationData.limit_comparison_of_error_tendsto_zero (l := l ×ˢ 𝓝[>] 0)
    (fun β => (blo_104 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem block_matrix_entropy_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, SupportedStochasticMatrix v sh w → int_real_matrix_pairing v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    GaussSumFactorizationData.is_compact_coordinate_extension.bddAbove_image (GaussSumFactorizationData.continuous_matrix_pairing v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, GaussSumFactorizationData.mem_integer_box_iff_1 h, rfl⟩⟩
theorem binary_pairing_le_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : SupportedStochasticMatrix (fun _ _ => 1) sh w) :
    int_real_matrix_pairing (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have height_bihomogeneous_le := h.row ()
  simp [int_real_matrix_pairing] at height_bihomogeneous_le ⊢
  rw [eq_sub_of_add_eq' height_bihomogeneous_le, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem EquivariantRadialContraction.normalized_gap_basis_sum {Q : configuration_space N → Prop} {f : prime_measure_space_type N} (h : EquivariantRadialContraction Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (c : ρ → κ) (hs : s.theta_value_entry_nonvanishing Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra eva_108; exact hq (by simp [eva_108])
    exact ⟨rfl, le_rfl⟩
end Ari_102
