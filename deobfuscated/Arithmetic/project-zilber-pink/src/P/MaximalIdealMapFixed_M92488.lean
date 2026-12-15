module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642
public import P.ExistsIterateCloseToConstant_M47972
public import P.BoundedParameterSetOfLoc_M68071
public import P.FinsetSumMemCone_M52545
public import P.PrimeWeightBoundOfUniformEstimate_M53282
public import P.BoundedZeroProjectionBoxCone_M42671
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.EntropyLeOfObservable_M67268
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsUniformTraceBound_M17797
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, characteristic_locus → Γ k) (s : κ → ℝ≥0)

theorem projection_kernel_box_cone_1 : BoxCone {y : h.W.M.F | y.mul_volume_ball_le_lintegral_of_circle_average = 0} where
  zero := Mri_100.projection_eq_zero_of_galois
  smul c x hx := by
    show (c • x).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, show x.mul_volume_ball_le_lintegral_of_circle_average = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, show x.mul_volume_ball_le_lintegral_of_circle_average = 0 from hx, show y.mul_volume_ball_le_lintegral_of_circle_average = 0 from hy, add_zero]

theorem maximal_ideal_map_fixed {y : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y.exists_maximal_ideal_of_valuation = y := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [hy, neg_zero, Mri_100.scalar_action_zero]

theorem local_coloring_action_zero (hL : ∀ k, Loc (Z k)) : (exists_iterate_close_to_constant h.W Z s).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (projection_kernel_box_cone_1 h).prime_power_fiber_scaling_finset_sum fun k _ => (projection_kernel_box_cone_1 h).smul _ _ (h.W.eventual_residue_invariants (eventual_residue_model_of_local (hL k))).1

theorem valuation_product_eq_sum_1 (int_109 : joint_observable_condition Z) {Θ : κ → Type} {A : ∀ k, characteristic_locus → Θ k} (h_loc_14464 : ∀ k, Loc (A k))
    (h_le_1240 : ∀ k, observable_relation (A k) (Z k)) :
    witt_lift_matrix_condition h.W (fun o k => A k o) = prime_power_fiber_scaling_finset_sum Finset.univ fun k => witt_lift_matrix_condition h.W (A k) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  apply MulAction.injective g
  beta_reduce
  rw [smul_finset_sum_character_1, smul_local_observable g (local_of_coordinatewise_local h_loc_14464)]
  have h1 : (fun k => g • witt_lift_matrix_condition h.W (A k)) = fun k => witt_lift_matrix_condition h.W (prime_power_lift_condition_reindex g (A k)) :=
    funext fun k => smul_local_observable g (h_loc_14464 k)
  rw [h1]
  exact tuple_valuation_eq_sum h.W (Z := fun k => prime_power_lift_condition_reindex g (A k))
    (fun k => fun _ _ hxy => h_le_1240 k _ _ (h_linIndep_45 k hxy)) hd

theorem weighted_log_card_sum_le (int_109 : joint_observable_condition Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, characteristic_locus → Θ k} (hA : ∀ k, siegel_uniformization_1 (A k)) (h_le_1240 : ∀ k, observable_relation (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition h.W (fun o k => A k o)) (exists_iterate_close_to_constant h.W Z s) := by
  have h_loc_14464 : ∀ k, Loc (A k) := fun k => (hL k).smooth_curve_pair_function (h_le_1240 k)
  rw [valuation_product_eq_sum_1 h Z int_109 h_loc_14464 h_le_1240, show exists_iterate_close_to_constant h.W Z s = prime_power_fiber_scaling_finset_sum Finset.univ (fun k => s k • witt_lift_matrix_condition h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.is_dense_of_hypotheses
  have key := (independent_box_cone_estimate (W := h.W) int_109 (Ari_102.PrimeLocalAnalysis.ResidueSums.indep_const_of_loc (local_of_coordinatewise_local hL))
    (𝒦 := fun k => {y : h.W.M.F | mem_polar_cone_1 y ∧ PrimeLocalAnalysis.bou_100 (Z k) y}) (fun k => bounded_zero_projection_box_cone (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => witt_lift_matrix_condition h.W (A k)) (x' := fun k => s k • witt_lift_matrix_condition h.W (Z k))
    (fun k => ⟨mem_polar_cone_of_local (h_loc_14464 k), (bounded_parameter_set_of_loc (h_loc_14464 k)).mono (h_le_1240 k)⟩)
    (fun k => smul_observable_mem (h := h) (hL k) (fun _ _ e => e) (s k))
    ((box_cone_and_is_closed_of_bounded_parameters _).1.zero) ((box_cone_and_is_closed_of_bounded_parameters _).1.zero)).2.2.1
  simp only [box_zero_eq_top, bilinear_form_zero_left, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, pairing_eq_entropy_of_observable (hL k) (h_le_1240 k), (hA k).H]

theorem weighted_log_card_estimate (int_109 : joint_observable_condition Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, characteristic_locus → Θ k} (hA : ∀ k, siegel_uniformization_1 (A k)) (h_le_1240 : ∀ k, observable_relation (A k) (Z k)) (p : PadicComplexValuation L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition h.W (fun o k => A k o)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant h.W Z s)) := by
  have h_loc_14464 : ∀ k, Loc (A k) := fun k => (hL k).smooth_curve_pair_function (h_le_1240 k)
  have h1 := NormalizedMeasureAction_1.valuation_extension_weight_eq h p (witt_lift_matrix_condition h.W (fun o k => A k o)) (exists_iterate_close_to_constant h.W Z s)
  have hm : (witt_lift_matrix_condition h.W (fun o k => A k o)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h.W.eventual_residue_invariants (eventual_residue_model_of_local (local_of_coordinatewise_local h_loc_14464))).1
  rw [maximal_ideal_map_fixed h hm, maximal_ideal_map_fixed h (local_coloring_action_zero h Z s hL)] at h1
  exact (weighted_log_card_sum_le h Z s int_109 hL hA h_le_1240).trans h1

theorem weighted_iterate_mem_polar (int_109 : joint_observable_condition Z) (hL : ∀ k, Loc (Z k)) : mem_polar_cone_1 (exists_iterate_close_to_constant h.W Z s) :=
  ((bounded_zero_projection_box_cone (h := h) (fun o k => Z k o)).prime_power_fiber_scaling_finset_sum fun k _ =>
    smul_observable_mem (h := h) (local_of_coordinatewise_local hL) (fun _ _ e => congrFun e k) (s k)).1

theorem bounded_parameter_of_local_family (hL : ∀ k, Loc (Z k)) : bou_100 (fun o k => Z k o) (exists_iterate_close_to_constant h.W Z s) :=
  (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun k _ => (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (hL k)).mono fun _ _ e => congrFun e k)

theorem exists_list_filtration_gluing {ι : Type} [DecidableEq ι] (I : ι → Finset prime_measure_index)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → configuration_space prime_measure_index)
    (hy : ∀ a, (y a).FiniteLeftContinuousFiltration (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, h.W.map_eq_zero_of_condition⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : configuration_space prime_measure_index, xa.FiniteLeftContinuousFiltration (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_space.empty_configuration_filtration, by rw [h0, MetricCone.nnreal_zero_smul]; exact h.W.map_eq_zero_of_condition⟩
      · exact ⟨(y a).eval_weighted_homogeneous_scale (t a), (hy a).eval_weighted_homogeneous_scale (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem masked_bounds_of_iterate (int_109 : joint_observable_condition Z) (hL : ∀ k, Loc (Z k)) : satisfies_masked_bounds h (exists_iterate_close_to_constant h.W Z s) := by
  classical
  obtain ⟨g, I, hd, h_linIndep_45⟩ := int_109.exists_reindex_disjoint_dependencies
  have hy : ∀ k, (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g (Z k)))).FiniteLeftContinuousFiltration (I k) :=
    fun k => configuration_space.filtration_of_evaluation_condition (depends_on_iff_kernel_condition.mp (h_linIndep_45 k))
  obtain ⟨x, hx, hF⟩ := exists_list_filtration_gluing h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • exists_iterate_close_to_constant h.W Z s = prime_power_fiber_scaling_finset_sum Finset.univ fun k => s k • h.W.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g (Z k)))) := by
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext k
    rw [smul_comm g (s k), smul_local_observable g (hL k)]
    rfl
  have hP : x.EventualResidueModel := ⟨_, hx⟩
  have hx' : h.W.F x = g • exists_iterate_close_to_constant h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : admissible_permutation (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.configuration_map_equivariant (g⁻¹) hP, ← h.W.smul_eq_left_mul_matrix, hx', inv_smul_smul]

theorem height_recurrence_bound (int_109 : joint_observable_condition Z) (hL : ∀ k, Loc (Z k)) :
    isi_100 (exists_iterate_close_to_constant h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts h.W ⟨2, two_ne_zero, by norm_num⟩ int_109 hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end com_125.Field.Quantitative_1.ScaleStepHypotheses
