module

public import P.SquareCornerBounds_M08298
import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.PairingSingletonEqIntegral_M94734
import P.ExistsUniformTraceBound_M30734
import P.FinsetSumCharacterCongr_M50030
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FiniteCoordinateStabilizerFinite_M94947
import P.SiegelUniformizationCompEquiv_M13429
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.ExistsColumnChoiceForDetProduct_M70893
import P.IndepCoordRestrict_M19871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem parameter_sum_bound (θ : ℝ≥0) (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) (A : characteristic_locus → Γ) (X : characteristic_locus → Δ)
    (h : siegel_uniformization_1 (exi_114 A X)) :
    mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y A ⊞₂ y.Y X) =
      mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y A) ⊞₂ mat_100 w.A.toNormalizedMeasureAction θ (y.Y X) := by
  have hA : siegel_uniformization_1 A := h.exists_level_three_translate
  have h_loc_20584 : siegel_uniformization_1 X := h.snd
  have hb := polar_transform_dist_bound hA h.alg_100 (ξ.fix A hA) (y.fix X h_loc_20584) θ (mem_polar_cone_of_eq_zero w.A.prod (ξ.mean A hA))
    (mem_polar_cone_of_eq_zero w.A.prod (centered_projection_eq_zero θ ξ A hA))
  have hpr : exi_148 (mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)) = 0 :=
    (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_of_eq_zero w.A.prod (centered_projection_eq_zero θ y X h_loc_20584))
  rw [hpr, show isi_100 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem combined_trace_bound {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : Inv_100 w (Γ × Γ₂)) (y : Inv_100 w (Δ × Δ₂))
    (A₁ : characteristic_locus → Γ) (A₂ : characteristic_locus → Γ₂) (X₁ : characteristic_locus → Δ) (X₂ : characteristic_locus → Δ₂)
    (h : siegel_uniformization_1 (exi_114 (exi_114 A₁ A₂) (exi_114 X₁ X₂))) :
    filtration_level_condition_bounded_filtration_map (exi_114 A₁ X₁) (ξ.Y (exi_114 A₁ A₂) ⊞₂ y.Y (exi_114 X₁ X₂)) =
      filtration_level_condition_bounded_filtration_map A₁ (ξ.Y (exi_114 A₁ A₂)) ⊞₂ filtration_level_condition_bounded_filtration_map X₁ (y.Y (exi_114 X₁ X₂)) := by
  have hN := mem_polar_cone_of_eq_zero w.A.prod (ξ.mean _ h.exists_level_three_translate)
  have hN₀ := mem_polar_cone_of_eq_zero w.A.prod (SiegelGeneratorStep.projection_zero_bounded_map A₁ (ξ.mean _ h.exists_level_three_translate))
  have hd := polar_comparison_of_indep h.alg_100 (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.exists_level_three_translate) (y.fix _ h.snd) hN hN₀
  have hpr : exi_148 (filtration_level_condition_bounded_filtration_map X₁ (y.Y (exi_114 X₁ X₂))) = 0 :=
    (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_of_eq_zero w.A.prod (SiegelGeneratorStep.projection_zero_bounded_map X₁ (y.mean _ h.snd)))
  rw [hpr, show isi_100 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem local_mean_square_one_valuation (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = y.Y X := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hfy := y.fix X hX
  have h_inj_66 : bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := bounded_parameter_set_of_loc hX.1
  have hu : bou_100 X (y.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := (box_cone_and_is_closed_of_bounded_parameters X).1.box _ hfy _ h_inj_66
  rw [signed_indicator_eq_and_abs hB hu 1, ← FilteredNilpotentGenerators.Is.top (W := w.A.toNormalizedMeasureAction) hB]
  have pri_108 : B.top w.A.toNormalizedMeasureAction ⊞₂ B.exi_106 w.A.toNormalizedMeasureAction = 0 := FilteredNilpotentGenerators.adj_100 B
  have hp : HomogeneousEliminationData (B.top w.A.toNormalizedMeasureAction) (B.exi_106 w.A.toNormalizedMeasureAction) (y.Y X) :=
    PrimeIndexedMeasures.elimination_of_disjoint (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hfy)
  have h1 := (HomogeneousEliminationData.opposite_translations_cancel pri_108 hp 0 1).2
  rw [zero_add, one_smul, one_smul, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at h1
  rw [one_smul, h1]
  exact FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 hfy (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge

theorem finite_action_zero_comparison {X : characteristic_locus → Γ} {W : characteristic_locus → Δ} (hX : Loc X) (hW : Loc W) (h_le_2645 : Indep X W)
    {u u' p : w.A.M.F} (hu : bou_100 X u) (hu' : bou_100 X u') (hp : bou_100 W p) (hu0 : u.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_loc_19033 : u'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hp0 : p.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := mem_polar_cone_of_eq_zero w.A.prod hu0
  have hN' := mem_polar_cone_of_eq_zero w.A.prod h_loc_19033
  have h_loc_21775 : mem_polar_cone_1 (u ⊞₂ u') := mem_polar_cone_of_eq_zero w.A.prod (by rw [Mri_100.filtration_sum_projection, hu0, h_loc_19033, add_zero])
  obtain ⟨hd, -, -⟩ := polar_cone_of_indep h_le_2645 hN hN' h_loc_21775 hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem local_mean_square_zero_3 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : characteristic_locus → Θ) (hX : siegel_uniformization_1 X) :
    mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F) = 0 := by
  have hm : (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)).mul_volume_ball_le_lintegral_of_circle_average = 0 := centered_projection_eq_zero θ (ExtendedRiemannHypothesis_1.FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Θ) X hX
  have hc : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : bou_100 (fun _ : characteristic_locus => ()) (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)) :=
    bounded_parameter_transform hc ((box_cone_and_is_closed_of_bounded_parameters _).1.zero) θ
  have h1 : filtration_level_condition_bounded_filtration_map (fun _ : characteristic_locus => ()) (mat_100 w.A.toNormalizedMeasureAction θ (0 : w.A.M.F)) = mat_100 w.A.toNormalizedMeasureAction θ 0 :=
    FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 hf (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge
  rw [bounded_filtration_map_const] at h1
  rw [← h1]
  exact (mem_polar_cone_iff_pairing_eq_zero _).1 (mem_polar_cone_of_eq_zero w.A.prod hm)

private theorem indep_coord_restrict {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : characteristic_locus → ∀ α, Γ α} (hX : siegel_uniformization_1 X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies ((joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (prime_power_lift_condition_reindex g (fun ω => X ω b)) (I b : Set prime_measure_index) := h_linIndep_45 b
  have h2 : DependsOn (prime_power_lift_condition_reindex g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset prime_measure_index) : Set prime_measure_index) := by
    intro ω ω' h
    funext β
    exact h_linIndep_45 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_supports h1 h2 hdisj).prime_power_lift_condition_reindex g⁻¹
  rwa [← FiniteMeasureModels.reindex_mul, ← FiniteMeasureModels.reindex_mul, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem projective_image_product_apply (θ : ℝ≥0) (F : ∀ α, Inv_100 w (Γ α)) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) :
    (global_bound_of_projective_image θ (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun α => global_bound_of_projective_image θ (F α)).Y X := by
  classical
  show mat_100 w.A.toNormalizedMeasureAction θ (Inv_100.evaluate_siegel_family F X) = Inv_100.evaluate_siegel_family (fun α => global_bound_of_projective_image θ (F α)) X
  unfold Inv_100.evaluate_siegel_family
  set E : ∀ α, characteristic_locus → Γ α := fun α o => X o α with hE
  have h_mem_1709 := (joint_iff_marginals_and_independence (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => mat_100 w.A.toNormalizedMeasureAction θ (x α) with hx'
  show mat_100 w.A.toNormalizedMeasureAction θ (prime_power_fiber_scaling_finset_sum Finset.univ x) = prime_power_fiber_scaling_finset_sum Finset.univ x'
  have hN : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (E α) (x α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod ((F α).mean _ (h_mem_1709.1 α)), (F α).fix _ (h_mem_1709.1 α)⟩
  have hN' : ∀ α, mem_polar_cone_1 (x' α) ∧ bou_100 (E α) (x' α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod (centered_projection_eq_zero θ (F α) _ (h_mem_1709.1 α)), bounded_parameter_of_uniform_1 θ (F α) _ (h_mem_1709.1 α)⟩
  obtain ⟨K, hK, h_le_6180, -⟩ := exists_pairing_cone_subset_polar h_mem_1709.2 hN
  obtain ⟨K', hK', h_arg_13939, h_arg_6582⟩ := exists_pairing_cone_subset_polar h_mem_1709.2 hN'
  have key : ∀ s : Finset σ, mat_100 w.A.toNormalizedMeasureAction θ (prime_power_fiber_scaling_finset_sum s x) = prime_power_fiber_scaling_finset_sum s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [prime_power_fiber_scaling_finset_sum] using local_mean_square_zero_3 θ X hX
    | @insert b s hb ih =>
      rw [uniformized_polar_family_bound hK hb (fun i _ => h_le_6180 i), uniformized_polar_family_bound hK' hb (fun i _ => h_arg_13939 i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := indep_coord_restrict hX hb
      have hfix : bou_100 (fun ω (β : s) => X ω β) (prime_power_fiber_scaling_finset_sum s x) := by
        intro g hg
        rw [smul_finset_sum_character_1]
        exact PrimeIndexedMeasures.finset_sum_character_congr_1 fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := polar_transform_dist_bound (h_mem_1709.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : exi_148 (mat_100 w.A.toNormalizedMeasureAction θ (prime_power_fiber_scaling_finset_sum s x)) = 0 := by
        rw [ih]
        exact (mem_polar_cone_iff_pairing_eq_zero _).1 (h_arg_6582 _ ((FiniteAverages.box_cone_of_additive_pairing hK').prime_power_fiber_scaling_finset_sum fun i _ => h_arg_13939 i))
      rw [hpr, show isi_100 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def prod_fun_equiv : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem push_weighted_product_apply [∀ α, Nonempty (Φ α)] (F : ∀ α, Inv_100 w (Γ α × Φ α)) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) :
    (push (exi_108 prod_fun_equiv (uniform_fibers_of_equiv prod_fun_equiv) (Inv_100.wei_100 F))).Y X = (Inv_100.wei_100 fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (∀ α, Φ α) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : siegel_uniformization_1 fun ω α => (X ω α, U ω α) := uniformization_comp_1 (uniform_fibers_of_equiv prod_fun_equiv) (exi_114 X U) h_le_5808
  have h_loc_21258 := (joint_iff_marginals_and_independence (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [push_family_apply_1 _ X U h_le_5808]
  have hR : (Inv_100.wei_100 fun α => push (F α)).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => filtration_level_condition_bounded_filtration_map (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show prime_power_fiber_scaling_finset_sum _ _ = _
    exact PrimeIndexedMeasures.finset_sum_character_congr_1 fun α _ => push_family_apply_1 (F α) _ _ (h_loc_21258.1 α)
  rw [hR]
  exact FiniteIndexMeasures.bounded_finset_sum_3 _ X U hV fun α => ⟨(F α).mean _ (h_loc_21258.1 α), (F α).fix _ (h_loc_21258.1 α)⟩

end Pi

end FiniteIndexData

end ExtendedRiemannHypothesis_1
