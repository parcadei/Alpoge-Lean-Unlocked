module

public import P.ExistsBihomogeneousCoordinates_M78255
import P.IntegrableMulOnFundamentalInterval_M03214
import P.NormalizedMeasureFamilyEstimate_M27911
import P.IntegrableStepSubIndicator_M80717
import P.MulVolumeBallLeLintegralOfCircleAverag_M13674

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

namespace SubmoduleLimitModel
variable {Q : configuration_space N → Prop} {J : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N} {M : Fin_101.{0} ℚ} {F : configuration_space N → M.F}
  (r : SubmoduleLimitModel Q J M F) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ)

omit [DecidableEq N] in
private theorem normalized_gap_basis_of_mem {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem jacobian_det_eq_chart_jacobian {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v)
    {x : κ → configuration_space N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : differentiable_at_jacobian_det v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (theta_functional_eq F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, wed_100⟩)

include r h in
private theorem projection_eq_zero_of_galois {x : configuration_space N} (hx : Q x) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have deg := r.jacobian_det_eq_chart_jacobian (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.exists_bihomogeneous_coordinates.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [jacobian_identity_eq_sum r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem dyadic_valuation_eq {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Mri_100.theta_add_two_smul (F x) (F x') := by
  have snd := Mri_100.integrable_snd_1 (F x) (F x')
  have lift_invariant_family : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Mri_100.theta_add_two_smul (F x) (F x')) := snd.add (integrable_const ϑ)
  have exists_large_parameter_threshold : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Mri_100.theta_add_two_smul (F x) (F x')) :=
    ContinuousAverages.int_107 ((Mri_100.integrable_fst_joint_measure (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂Mri_100.theta_add_two_smul (F x) (F x') := by
    rw [← r.deg _ (normalized_gap_basis_of_mem hx hx' ϑ), theta_functional_eq, ← integral_max_shift_eq r.mass]
    simp only [DerivationEmbeddingInvariance.exi_114, apply_ite F]
  simp only [deg, split]
  rw [integral_add lift_invariant_family exists_large_parameter_threshold, integral_add snd (integrable_const ϑ), ← Mri_100.integral_snd_eq, r.projection_eq_zero_of_galois h hx',
    integral_const, Mri_100.pair_measure_univ, Fin_101.weight_integral_eq_double_sum, r.mass, one_smul, zero_add]

private theorem law_eq_scaled_gaussian {x : configuration_space N} (hx : Q x) :
    (F x).exists_computable_theta_level = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine is_admissible_residue_matrix.filtration_measure_eq_gaussian fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← is_admissible_residue_matrix.pairing_eq_integral_pos_part, ← r.zero, ← r.dyadic_valuation_eq hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.filtration_agrees_on_finset,
    hI.configuration_dist_zero]

theorem eventually_bounded_matrix_ratio {x : configuration_space N} (hx : Q x) (b : ℝ) : Fin_101.eta_100 ((F x).step b) = matrix_scale_bound x.norm b := by
  rw [← Fin_101.val_eq_ratio_multiplier, ← Mri_100.measure_ici_eq_step, r.law_eq_scaled_gaussian hQ h hx, is_admissible_residue_matrix.gaussian_scale_tail]
theorem measure_singleton_eq_zero_1 {x : configuration_space N} (hx : Q x) (h0 : x ≠ configuration_space.exists_bounded_local_ideal_expansion) (b : ℝ) : (F x).exists_computable_theta_level {b} = 0 := by
  rw [r.law_eq_scaled_gaussian hQ h hx, is_admissible_residue_matrix.scaled_gaussian_singleton (mt (hQ.plus hx).place_norm_eq_zero_iff.1 h0)]

private theorem point_reindexing_relation {x x' : configuration_space N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ) :
    J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ = Mri_100.exists_monic_annihilator_of_commute (F x) (F x') ϑ := by
  rw [r.dyadic_valuation_eq hQ h hx hx', Mri_100.chain_eq_of_comparable_steps _ _ _ theta_pos_1, add_sub_cancel_left]

theorem dist_sq_eq_symm_integral {x x' : configuration_space N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => Mri_100.exists_monic_annihilator_of_commute (F x) (F x') ϑ + Mri_100.exists_monic_annihilator_of_commute (F x') (F x) ϑ)
      (fun ϑ => (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ theta_pos_1 => by
    simp only [r.point_reindexing_relation hQ h hx hx' (le_of_lt theta_pos_1), r.point_reindexing_relation hQ h hx' hx (le_of_lt theta_pos_1)]
  refine ⟨((Mri_100.integrable_on_positive_ray _ _).add (Mri_100.integrable_on_positive_ray _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ Mri_100.exists_monic_annihilator_of_commute y y' ϑ := fun _ _ _ => integral_nonneg fun _ => Con_101.rel_nonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, Mri_100.dist_eq_sqrt_integral,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem bound_of_finite_agreement {x x' : configuration_space N} (hx : Q x) (hx' : Q x') : J (DerivationEmbeddingInvariance.exi_114 x x' 0) ≤ dist (F x) (F x') := by
  have e := r.point_reindexing_relation hQ h hx hx' le_rfl
  simp only [sub_zero, Mri_100.exists_monic_annihilator_of_commute] at e
  exact e.trans_le (Mri_100.integral_rel_steps_le_dist (L := M.Sub Unit) r.mass _ _)
theorem dist_eq_configuration_dist {I : Finset N} {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    dist (F x) (F x') = configuration_space.configuration_dist I x x' := by
  have comm : configuration_space.configuration_dist I x' x = configuration_space.configuration_dist I x x' := by
    simp only [configuration_space.configuration_dist, sub_sq_comm (x.hom_congruence_of_trace_nondegenerate I _)]
  have sq := (r.dist_sq_eq_symm_integral hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    is_admissible_residue_matrix.integral_scale_threshold_1] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem projection_coloring_eq {x : configuration_space N} (hx : Q x) : (F x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.projection_eq_zero_of_galois h hx, by rw [isi_100, ← r.zero, r.dist_eq_configuration_dist hQ h hx hQ.zero hI.filtration_agrees_on_finset, hI.configuration_dist_zero]⟩
theorem weighted_scale_eval {x : configuration_space N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.eval_weighted_homogeneous_scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.weighted_evaluation_set_inclusion pos one_pos
  have exists_uniform_weight_relation := hI.dist_scaled_eq_abs_sub_mul_norm pos one_pos
  rw [configuration_space.weighted_scale_one] at chain exists_uniform_weight_relation
  refine is_admissible_residue_matrix.eq_smul_of_norm_dist ?_ ?_
  · rw [(r.projection_coloring_eq hQ h (hQ.scale hx pos)).2, (r.projection_coloring_eq hQ h hx).2, (hQ.plus hx).norm_scale_1 pos]
  · rw [r.dist_eq_configuration_dist hQ h (hQ.scale hx pos) hx chain, exists_uniform_weight_relation, (r.projection_coloring_eq hQ h hx).2]
theorem finite_rank_measure_comparison {I : Type*} (l : Filter I) (Q' : configuration_space N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' configuration_space.exists_bounded_local_ideal_expansion)
    (M' : I → Fin_101.{0} ℚ) (hM' : ∀ i, (M' i).paired_integrals_eq_diagonal = 1) (F' : ∀ i, configuration_space N → (M' i).F)
    (h0 : ∀ i, F' i configuration_space.exists_bounded_local_ideal_expansion = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q' →
      Tendsto (fun i => configuration_measure (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubmoduleExpr ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => Fin_101.eta_100 (M := M' i) (w.eval (configuration_slice Q' (F' i)))) l
      (𝓝 (Fin_101.eta_100 (M := M) (w.eval (configuration_slice Q' F)))) := by
  refine SubmoduleExpr.measure_matrix_convergence l M' _ M _ (fun v a => ?_) w
  refine is_admissible_residue_matrix.normalized_measure_family_estimate l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = configuration_space.exists_bounded_local_ideal_expansion) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.measure_singleton_eq_zero_1 hQ h (le _ x.2) hx) (fun v c β wed_100 => ?_) v a
  rw [r.jacobian_det_eq_chart_jacobian wed_100 fun k => le _ (c k).2]
  simpa only [theta_functional_eq] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, wed_100⟩

private theorem configuration_expansion_comparison {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : infinite_place_bounds_1} (z : x a₀ = configuration_space.exists_bounded_local_ideal_expansion) (z' : ∀ a, x a = configuration_space.exists_bounded_local_ideal_expansion → x' a = configuration_space.exists_bounded_local_ideal_expansion)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (β : κ → ℝ),
      integer_matrix_condition_4 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinite_place_bounds_1 × ℝ)) :
    Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (a i).elim ⊤ (indexed_level_subspace fun c => F (x' c))) =
      Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (a i).elim ⊤ (indexed_level_subspace fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (is_admissible_residue_matrix.normalized_measure_family_estimate (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = configuration_space.exists_bounded_local_ideal_expansion) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.measure_singleton_eq_zero_1 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.jacobian_det_eq_chart_jacobian hw fun k => hx (c k), r.jacobian_det_eq_chart_jacobian hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem configuration_comparison_of_matching_support {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = configuration_space.exists_bounded_local_ideal_expansion ∧ x' a = configuration_space.exists_bounded_local_ideal_expansion) (z' : ∀ a, x a = configuration_space.exists_bounded_local_ideal_expansion ↔ x' a = configuration_space.exists_bounded_local_ideal_expansion)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (β : κ → ℝ),
      integer_matrix_condition_4 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinite_place_bounds_1) (b : κ → ℝ) :
    Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (F (x' (a i))).step (b i)) =
      Fin_101.eta_100 (M := M) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => (F (x (a i))).step (b i)) :=
  r.configuration_expansion_comparison hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem exists_witt_coefficients_of_support_bound : ∃ (M' : Fin_101.{0} ℚ) (F' : configuration_space N → M'.F), SubmoduleLimitModel Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.SubspaceDivisorData (configuration_submodules Q F') ι = Set.univ := by
  have the_104 := Fin_101.measure_preserving_ultrafilter_map (M := M) (𝒰 := configuration_submodules Q F)
  have lift : ∀ x, ∃ y, Q x → Fin_101.map_mem_cone_of_maps_generators (M.generated_measure_inclusion (configuration_submodules Q F)) (the_104 Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := Fin_101.range_eq_stepwise_divisor_data.ge fun a =>
        Fin_101.mem_divisor_data_of_generated (𝒰 := configuration_submodules Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.generated_measure_inclusion (configuration_submodules Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, Fin_101.map_filtration_step_2]
  refine ⟨M.gen (configuration_submodules Q F), F', ⟨r.mass, (Fin_101.isometry_cone_map _ (the_104 Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, Fin_101.cone_map_zero]
  · rw [← r.deg s hs, theta_functional_eq, theta_functional_eq, ← is_admissible_residue_matrix.jacobian_det_map_cone the_104]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← Fin_101.generated_divisor_data_eq_univ]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, the_104.fin_cast_injective (e.trans (step x a hx).symm)⟩⟩
theorem base_preserving_action_on_lattice (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (configuration_submodules Q F) ι = Set.univ) :
    ∃ a : int_102.AdmissibleSubobjectAction (configuration_permutation_subgroup N) M.toint_102,
      (∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((a.hom g).app ι S) = Fin_101.eta_100 S) ∧
      ∀ (g : configuration_permutation_subgroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (configuration_permutation_subgroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (configuration_slice Q F) = configuration_submodules Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.base_preserving_action_on_lattice (G := configuration_permutation_subgroup N) (configuration_slice Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← Fin_101.column_gradient_estimate, ← Fin_101.column_gradient_estimate]
    exact (r.configuration_expansion_comparison hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, configuration_space.move_base_configuration])
      (fun v c β wed_100 => h.exists_bihomogeneous_coordinates.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, wed_100⟩ g.2) t c).symm
  exact ⟨a.toAdmissibleSubobjectAction, a.eta_100, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end SubmoduleLimitModel

end Ari_102
