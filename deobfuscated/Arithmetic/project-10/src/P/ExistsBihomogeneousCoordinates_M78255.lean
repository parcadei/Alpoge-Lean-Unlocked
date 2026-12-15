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
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have mat_110 : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_ofNat]
    ring
  rw [box, mid, MetricCone.stable_subset_smul _ _ _ (by norm_num)]
  exact eq_segment_point_of_dist_le (by norm_num) (by rw [mat_110, dist_comm, h₁]) (by rw [h₂, ← mat_110]; norm_num)
theorem configuration_function_condition.configuration_map_normalization {K : Type} [Field K] {M : Fin_101.{u} K} (hm : M.paired_integrals_eq_diagonal = 1) {Q : configuration_space N → Prop}
    (hQ : ConfigurationCone Q) {F : configuration_space N → M.F} (h : configuration_function_condition Q F) :
    F configuration_space.exists_bounded_local_ideal_expansion = 0 ∧ (∀ x, Q x → (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F x) = x.norm ∧
      (∀ b, Fin_101.eta_100 ((F x).step b) = matrix_scale_bound x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → configuration_space.agree_on_finset I x x' →
      matrix_family_bilinear_form (F x) (F x') = configuration_space.pairing_eq_weighted_sum I x x' ∧ dist (F x) (F x') = configuration_space.configuration_dist I x x' ∧
      ∀ ϑ, configuration_measure F (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ := by
  refine ⟨GaussSumFactorizationData.map_eq_zero_of_condition h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨GaussSumFactorizationData.independent_sum_matrix_estimate h hx hx' hc, GaussSumFactorizationData.galois_family_estimate h hx hx' hc, GaussSumFactorizationData.configuration_threshold_eq_add h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨GaussSumFactorizationData.projection_coloring_eq h hx hI, GaussSumFactorizationData.witt_matrix_residue_comparison h hx hI, GaussSumFactorizationData.eventually_bounded_matrix_ratio h hx hI, fun _ => GaussSumFactorizationData.weighted_scale_eval h hQ hx⟩
private theorem lift_projective_chain_of_nonneg {I : Finset N} {x : configuration_space N} (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    (x.lift ϱ I).ProjectiveKobayashiChain :=
  ⟨⟨I, h.lift h_loc_1054⟩, fun t ht => by
    rw [configuration_space.lift, ite_eq_left ht, configuration_space.relative_differential_annulus_bound, hx.2 _ (by linarith), bot_sup_eq, FiniteSumIntegration_1.exceptional_inf_eq_bot]⟩
theorem NormalizedMeasureModel.map_lift_configuration (m : NormalizedMeasureModel N) {I : Finset N} {x : configuration_space N} (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ m.F x := by
  have below := (h.exists_agreeing_integral_tuple ϱ.2 le_rfl).1
  have top := (h.exists_agreeing_integral_tuple le_rfl le_rfl).2.1
  rw [h.local_test_iff_exists_nearby_root] at below top
  exact GaussSumFactorizationData.lift_pairing_eq_smul m.normal (lift_projective_chain_of_nonneg hx h ϱ.2) hx (configuration_space.chain_of_power_series_evaluation (I := I) le_rfl) below
    (h.exists_agreeing_integral_tuple ϱ.2 le_rfl).2.1 top fun u hu => configuration_space.translated_configuration_pairing h hu ϱ.2
theorem NormalizedMeasureModel.rep (m : NormalizedMeasureModel N) : SubmoduleLimitModel configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) m.M m.F :=
  ⟨m.mass, (configuration_function_condition.configuration_map_normalization m.mass configuration_chain_closed m.normal).1, fun _ _ => rfl⟩
private theorem NormalizedMeasureModel.configuration_measure_move_invariant (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ)
    (g : Equiv.Perm (local_residue_space N)) (hs : ∀ i, (s.x i).ProjectiveKobayashiChain) (hg : admissible_permutation g) :
    configuration_measure m.F (s.transform_theta_relations (configuration_space.move g)) = configuration_measure m.F s := by
  rw [theta_functional_eq, theta_functional_eq]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem NormalizedMeasureModel.configuration_measure_filtration_comparison (m : NormalizedMeasureModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : DerivationEmbeddingInvariance N ρ κ) (I I' : Finset N) (x' : configuration_space N) (hs : s.theta_value_entry_nonvanishing configuration_space.ProjectiveKobayashiChain) (on : s.power_series_evaluation_condition I) (hx' : x'.ProjectiveKobayashiChain)
    (finset_condition_4 : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') : configuration_measure m.F (s.transform_theta_relations fun x => x.add x') = configuration_measure m.F s := by
  have box := GaussSumFactorizationData.step_family_weight_bound m.mass hs.2 (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', finset_condition_4, rfl⟩) s.β
  rw [GaussSumFactorizationData.projection_coloring_eq m.normal hx' finset_condition_4, mul_zero, add_zero] at box
  rw [theta_functional_eq, theta_functional_eq, ← box]
  simp only [DerivationEmbeddingInvariance.transform_theta_relations, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) finset_condition_4 hd]
private theorem NormalizedMeasureModel.exists_bihomogeneous_coordinates (m : NormalizedMeasureModel N) : EquivariantRadialContraction configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) where
  add := configuration_measure_add m.mass _ _
  diag x β hx := by
    rw [theta_functional_eq]
    refine (jacobian_identity_eq_sum m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).x j = x j from rfl, GaussSumFactorizationData.projection_coloring_eq m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := configuration_comparison m.mass _ _
  exi_200 := configuration_balance m.mass _ _
  move s g hs := m.configuration_measure_move_invariant s g hs.1
  context := m.configuration_measure_filtration_comparison
  raise := configuration_reweight_add m.mass _ _
theorem NormalizedMeasureModel.is_model_iff_integral_projective_family (m : NormalizedMeasureModel N) : IntegralProjectiveFamily configuration_space.ProjectiveKobayashiChain (configuration_measure m.F) m.Δ where
  exists_bihomogeneous_coordinates := m.exists_bihomogeneous_coordinates
  prime_family_compatible_of_local := m.prime_family_compatible_of_local
  unit s i q hq _ _ := configuration_scale_invariant m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).eval_weighted_homogeneous_scale ξ) = ξ • m.F (s.x i) := fun i =>
      GaussSumFactorizationData.weighted_scale_eval m.normal configuration_chain_closed (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [theta_functional_eq, theta_functional_eq, ← difference_smul m.mass hs.2]
    simp only [DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, smul]
  convex s hs := (convex_on_difference m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (theta_functional_eq m.F (s.reweight_theta_relations β)).symm
  pair _ _ _ ϑ hx hx' hc := GaussSumFactorizationData.configuration_threshold_eq_add m.normal m.mass hx hx' hc ϑ

theorem limit_of_functional_bounds {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (blo_104 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ SupportedStochasticMatrix v sh w ∧
      d i ≤ int_real_matrix_pairing v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ SupportedStochasticMatrix v sh w ∧ d' ≤ int_real_matrix_pairing v w := by
  refine GaussSumFactorizationData.limit_comparison_of_error_tendsto_zero (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (blo_104 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem block_matrix_entropy_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, SupportedStochasticMatrix v sh w → int_real_matrix_pairing v w ≤ C :=
  let ⟨C, hC⟩ := GaussSumFactorizationData.is_compact_coordinate_extension.bddAbove_image (GaussSumFactorizationData.continuous_matrix_pairing v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, GaussSumFactorizationData.mem_integer_box_iff_1 h, rfl⟩⟩
theorem binary_pairing_le_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : SupportedStochasticMatrix (fun _ _ => 1) sh w) :
    int_real_matrix_pairing (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [int_real_matrix_pairing, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem EquivariantRadialContraction.normalized_gap_basis_sum {Q : configuration_space N → Prop} {f : prime_measure_space_type N} (h : EquivariantRadialContraction Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (c : ρ → κ) (hs : s.theta_value_entry_nonvanishing Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end Ari_102
