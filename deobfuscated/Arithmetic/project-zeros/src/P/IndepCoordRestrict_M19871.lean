module
public import P.SquareCornerBounds_M08298
import P.DistLeOfObservableFamilyClose_M80661
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.PairingSingletonEqIntegral_M94734
import P.FinsetSumCharacterCongr_M50030
import P.FiniteCoordinateStabilizerFinite_M94947
import P.SiegelUniformizationCompEquiv_M13429
import P.ExistsLipschitzRemainder_M12605

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteIndexMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem indep_coord_restrict {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : characteristic_locus → ∀ α, Θ α} (hV : siegel_uniformization_1 V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies ((joint_iff_marginals_and_independence (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (prime_power_lift_condition_reindex g (fun ω => V ω b)) (I b : Set prime_measure_index) := h_linIndep_45 b
  have h2 : DependsOn (prime_power_lift_condition_reindex g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset prime_measure_index) : Set prime_measure_index) := by
    intro ω ω' h
    funext β
    exact h_linIndep_45 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_supports h1 h2 hdisj).prime_power_lift_condition_reindex g⁻¹
  rwa [← FiniteMeasureModels.reindex_mul, ← FiniteMeasureModels.reindex_mul, inv_mul_cancel] at hi

private theorem bounded_filtration_map_zero {Θ : Type} (Z : characteristic_locus → Θ) : filtration_level_condition_bounded_filtration_map Z (0 : w.A.M.F) = 0 :=
  FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge

theorem bounded_finset_sum_3 (y : σ → w.A.M.F) (X : characteristic_locus → ∀ α, Γ α) (U : characteristic_locus → ∀ α, Φ α)
    (h_le_5808 : siegel_uniformization_1 fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun ω => (X ω α, U ω α)) (y α)) :
    filtration_level_condition_bounded_filtration_map X (prime_power_fiber_scaling_finset_sum Finset.univ y) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => filtration_level_condition_bounded_filtration_map (fun ω => X ω α) (y α) := by
  classical
  have hV := (joint_iff_marginals_and_independence (E := fun α ω => (X ω α, U ω α))).1 h_le_5808
  set z : σ → w.A.M.F := fun α => filtration_level_condition_bounded_filtration_map (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, observable_relation (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have h_le_2894 : ∀ α, mem_polar_cone_1 (y α) ∧ bou_100 (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod (hy α).1, (hy α).2⟩
  have h_le_7404 : ∀ α, mem_polar_cone_1 (z α) ∧ bou_100 (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod (SiegelGeneratorStep.projection_zero_bounded_map _ (hy α).1), (SiegelGeneratorStep.bounded_filtration_map_mem _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, h_le_6180, -⟩ := exists_pairing_cone_subset_polar hV.2 h_le_2894
  obtain ⟨K', hK', h_arg_13939, h_arg_6582⟩ := exists_pairing_cone_subset_polar hV.2 h_le_7404
  have key : ∀ s : Finset σ, filtration_level_condition_bounded_filtration_map (fun ω (β : s) => X ω β) (prime_power_fiber_scaling_finset_sum s y) = prime_power_fiber_scaling_finset_sum s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [prime_power_fiber_scaling_finset_sum] using bounded_filtration_map_zero (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [uniformized_polar_family_bound hK hb (fun i _ => h_le_6180 i), uniformized_polar_family_bound hK' hb (fun i _ => h_arg_13939 i)]
      have hc : filtration_level_condition_bounded_filtration_map (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ prime_power_fiber_scaling_finset_sum s y) =
          filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ prime_power_fiber_scaling_finset_sum s y) := by
        refine filtration_map_eq_of_mutual_observability (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        indep_coord_restrict h_le_5808 hb
      have hfix : bou_100 (fun ω (β : s) => (X ω β, U ω β)) (prime_power_fiber_scaling_finset_sum s y) := by
        intro g hg
        rw [smul_finset_sum_character_1]
        exact PrimeIndexedMeasures.finset_sum_character_congr_1 fun β hβ =>
          ((h_le_2894 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := polar_comparison_of_indep hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (h_le_2894 b).2 hfix (h_le_2894 b).1 (h_le_7404 b).1
      have hpr : exi_148 (filtration_level_condition_bounded_filtration_map (fun ω (β : s) => X ω β) (prime_power_fiber_scaling_finset_sum s y)) = 0 := by
        rw [ih]
        exact (mem_polar_cone_iff_pairing_eq_zero _).1 (h_arg_6582 _ ((FiniteAverages.box_cone_of_additive_pairing hK').prime_power_fiber_scaling_finset_sum fun i _ => h_arg_13939 i))
      rw [hpr, show isi_100 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine filtration_map_eq_of_mutual_observability (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteIndexMeasures
