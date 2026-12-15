module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.PairCoordinateInjective_M82874
public import P.UniformizationReindex_M81307
public import P.FiltrationEstimateOfIndep_M23301
public import P.EntropyLeLogCardOfLoc_M03106
public import P.SumCharacterEqJointCondition_M70864
public import P.SumCharacterMap_M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueCountLowerBound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

private theorem uniform_of_disjoint_coordinates {σ κ : Type} [Fintype σ] [Fintype κ] {Γ : σ → Type} {Y : ∀ α, characteristic_locus → Γ α}
    (hY : joint_observable_condition Y) (b : σ → κ) {Δ : κ → Type} (X : ∀ k, characteristic_locus → Δ k) (hL : ∀ k, Loc (X k))
    (hX : ∀ k ω ω', (∀ α, b α = k → Y α ω = Y α ω') → X k ω = X k ω') : joint_observable_condition X := by
  classical
  obtain ⟨g, I, hd, hI⟩ := hY.exists_reindex_disjoint_dependencies
  let I' : κ → Finset prime_measure_index := fun k => (Finset.univ.filter fun α => b α = k).biUnion I
  have h1 : joint_observable_condition fun k => prime_power_lift_condition_reindex g (X k) := by
    refine independent_of_disjoint_dependencies (I := I') (fun k => ?_) ?_
    · intro ω ω' hω
      apply hX k
      intro α hα
      apply hI α
      intro n hn
      apply hω
      simp only [I', Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      exact ⟨α, hα, hn⟩
    · intro k k' hkk'
      simp only [I']
      rw [Finset.disjoint_biUnion_left]
      intro α hα
      rw [Finset.disjoint_biUnion_right]
      intro α' hα'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα hα'
      exact hd (fun h => hkk' (by rw [← hα, ← hα', h]))
  refine ⟨hL, fun c => ?_⟩
  have key := h1.2 c
  have exi_115 : Loc fun ω => ∀ k, X k ω = c k := (Loc.wei_100 hL).comp (fun y : ∀ k, Δ k => ∀ k, y k = c k)
  rw [show (fun ω => ∀ k, prime_power_lift_condition_reindex g (X k) ω = c k) = prime_power_lift_condition_reindex g (fun ω => ∀ k, X k ω = c k) from rfl,
    frame_matrix_reindex_eq g exi_115] at key
  rw [key]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (fun ω => prime_power_lift_condition_reindex g (X k) ω = c k) = prime_power_lift_condition_reindex g (fun ω => X k ω = c k) from rfl]
  exact frame_matrix_reindex_eq g (show Loc fun ω => X k ω = c k from (hL k).comp (fun y => y = c k))

theorem invariant_family_residue_bound {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h_mem_481 : siegel_uniformization_1 (exi_114 B' Z)) :
    matrix_family_bilinear_form ((siegel_family_product e J u).Y (fun o => combine_residue_families_1 (B' o) (Z o))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') =
      ∑ π, matrix_family_bilinear_form ((siegel_family_product PrimeMeasure_12.variable_change_equiv (fun i => J (PrimeMeasure_12.pair_coordinate e π i)) u).Y
          (fun o => combine_residue_families_1 (fun i => B' o (PrimeMeasure_12.pair_coordinate e π i)) (fun i => Z o (PrimeMeasure_12.pair_coordinate e π i))))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o i => B' o (PrimeMeasure_12.pair_coordinate e π i)) +
        ∑ i : h_arg_11590, matrix_family_bilinear_form ((J (e (Sum.inr i))).Y (fun o => combine_residue_families_1 (B' o) (Z o) (e (Sum.inr i))))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o (e (Sum.inr i))) := by
  classical
  set V : characteristic_locus → Box Q := fun o => combine_residue_families_1 (B' o) (Z o) with h_arg_13208
  have hV : siegel_uniformization_1 V := FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ h_mem_481
  have hS : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (V o) := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) _ hV
  set sequence_index_bound : ∀ α, characteristic_locus → ZMod (Q α) := fun α o => e.finite_polynomial_system_estimate u (V o) α with hXs
  have h_mem_3 := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun ω α => sequence_index_bound α ω from hS)
  set x : σ → w.A.M.F := fun α => (J α).Y (sequence_index_bound α) with h_arg_1444
  have h_loc_6434 : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (sequence_index_bound α) (x α) := fun α =>
    ⟨mem_polar_cone_of_action_eq_zero ((J α).mean _ (h_mem_3.1 α)), (J α).fix _ (h_mem_3.1 α)⟩
  obtain ⟨𝒦, h_loc_5357, h_arg_9645, -⟩ := exists_pairing_cone_subset_polar h_mem_3.2 h_loc_6434
  have h_loc_11213 : (siegel_family_product e J u).Y V = prime_power_fiber_scaling_finset_sum Finset.univ x := rfl
  let eval_sum_elim_eq_algebra_map_mul : Pl ⊕ h_arg_11590 → w.A.M.F := fun k =>
    Sum.elim (fun π => prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin 2 => x (PrimeMeasure_12.pair_coordinate e π i)) (fun i => x (e (Sum.inr i))) k
  have h_mem_735 : ∀ k, eval_sum_elim_eq_algebra_map_mul k ∈ 𝒦 := by
    intro k
    cases k with
    | inl π => exact h_loc_5357.finset_sum_mem_cone fun i _ => h_arg_9645 _
    | inr i => exact h_arg_9645 _
  have hreg : prime_power_fiber_scaling_finset_sum Finset.univ x = prime_power_fiber_scaling_finset_sum Finset.univ eval_sum_elim_eq_algebra_map_mul := by
    refine h_loc_5357.sum_character_congr (fun α _ => h_arg_9645 α) (fun k _ => h_mem_735 k) fun z hz => ?_
    rw [Fintype.sum_sum_type]
    simp only [eval_sum_elim_eq_algebra_map_mul, Sum.elim_inl, Sum.elim_inr]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [h_loc_5357.sum_bilinear_form_le hz fun i _ => h_arg_9645 _]
    rfl
  let h_loc_8158 : Pl ⊕ h_arg_11590 → Type := Sum.elim (fun π => (∀ i : Fin 2, ZMod (Q (PrimeMeasure_12.pair_coordinate e π i))) ×
      (∀ i : Fin 2, ZMod (N (PrimeMeasure_12.pair_coordinate e π i)))) (fun i => ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))))
  let h_loc_24608 : ∀ k, characteristic_locus → h_loc_8158 k := fun k => match k with
    | .inl π => fun o => ((fun i => B' o (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z o (PrimeMeasure_12.pair_coordinate e π i)))
    | .inr i => fun o => (B' o (e (Sum.inr i)), Z o (e (Sum.inr i)))
  let h_loc_18173 : Pl ⊕ h_arg_11590 → Type := Sum.elim (fun π => ∀ i : Fin 2, ZMod (Q (PrimeMeasure_12.pair_coordinate e π i)))
      (fun i => ZMod (Q (e (Sum.inr i))))
  let matrix_reindex_condition : ∀ k, characteristic_locus → h_loc_18173 k := fun k => match k with
    | .inl π => fun o i => B' o (PrimeMeasure_12.pair_coordinate e π i)
    | .inr i => fun o => B' o (e (Sum.inr i))
  have h_loc_23839 : siegel_uniformization_1 fun ω α => (B' ω α, Z ω α) := by
    let f : Box Q × Box N ≃ ∀ α, ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p α => (p.1 α, p.2 α), invFun := fun t => (fun α => (t α).1, fun α => (t α).2),
        left_inv := fun p => rfl, right_inv := fun t => rfl }
    exact siegel_uniformization_comp_equiv h_mem_481 f
  have hY := (joint_iff_marginals_and_independence.1 h_loc_23839).2
  have h_loc_20694 : Loc (exi_114 B' Z) := h_mem_481.1
  have h_loc_20443 : ∀ k, observable_relation (h_loc_24608 k) (exi_114 B' Z) := by
    intro k ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    cases k with
    | inl π =>
      show ((fun i => B' ω (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω (PrimeMeasure_12.pair_coordinate e π i))) =
        ((fun i => B' ω' (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω' (PrimeMeasure_12.pair_coordinate e π i)))
      rw [h.1, h.2]
    | inr i =>
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [h.1, h.2]
  have h_loc_24291 : ∀ k, Loc (h_loc_24608 k) := fun k => h_loc_20694.smooth_curve_pair_function (h_loc_20443 k)
  have h_loc_3096 : joint_observable_condition h_loc_24608 := by
    refine uniform_of_disjoint_coordinates hY (fun α => (e.symm α).elim (fun t => Sum.inl t.1) Sum.inr) h_loc_24608 h_loc_24291 ?_
    intro k ω ω' h
    cases k with
    | inl π =>
      have hi : ∀ i : Fin 2, B' ω (PrimeMeasure_12.pair_coordinate e π i) = B' ω' (PrimeMeasure_12.pair_coordinate e π i) ∧
          Z ω (PrimeMeasure_12.pair_coordinate e π i) = Z ω' (PrimeMeasure_12.pair_coordinate e π i) := fun i => by
        have := h (PrimeMeasure_12.pair_coordinate e π i) (by simp [PrimeMeasure_12.pair_coordinate])
        simpa using this
      show ((fun i => B' ω (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω (PrimeMeasure_12.pair_coordinate e π i))) =
        ((fun i => B' ω' (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω' (PrimeMeasure_12.pair_coordinate e π i)))
      exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
    | inr i =>
      have := h (e (Sum.inr i)) (by simp)
      simp only [Prod.mk.injEq] at this
      show (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i)))
      rw [this.1, this.2]
  have h_loc_20350 : ∀ k, observable_relation (matrix_reindex_condition k) (h_loc_24608 k) := by
    intro k ω ω' h
    cases k with
    | inl π =>
      have h' : ((fun i => B' ω (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω (PrimeMeasure_12.pair_coordinate e π i))) =
        ((fun i => B' ω' (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω' (PrimeMeasure_12.pair_coordinate e π i))) := h
      exact congrArg Prod.fst h'
    | inr i =>
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      exact congrArg Prod.fst h'
  have h_le_3745 : joint_observable_condition matrix_reindex_condition := joint_observable_condition.joint_observable_of_related h_loc_3096 h_loc_20350
  have h_loc_7237 : ∀ k, Loc (matrix_reindex_condition k) := fun k => (h_loc_24291 k).smooth_curve_pair_function (h_loc_20350 k)
  have h_le_6850 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = prime_power_fiber_scaling_finset_sum Finset.univ fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (matrix_reindex_condition k) := by
    rw [com_125.sum_character_eq_joint_condition w.A h_le_3745 h_loc_7237]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | i
      · have := congrFun (congrFun h (Sum.inl π)) i
        exact this
      · exact congrFun h (Sum.inr i)
    · funext k
      cases k with
      | inl π => exact funext fun i => congrFun h _
      | inr i => exact congrFun h _
  have h_loc_23980 : ∀ π, ¬ e.torus_realization_condition (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_loc_2142 : ∀ i, ¬ e.torus_realization_condition (e (Sum.inr i)) := by
    rintro i ⟨π', h⟩
    have := e.injective h
    simp at this
  have h_lt_901 : ¬ PrimeMeasure_12.variable_change_equiv.torus_realization_condition (1 : Fin 2) := by
    rintro ⟨π, h⟩
    cases π
    exact absurd h (by decide)
  have h_loc_20923 : ∀ π, (siegel_family_product PrimeMeasure_12.variable_change_equiv (fun i => J (PrimeMeasure_12.pair_coordinate e π i)) u).Y
      (fun o => combine_residue_families_1 (fun i => B' o (PrimeMeasure_12.pair_coordinate e π i)) (fun i => Z o (PrimeMeasure_12.pair_coordinate e π i))) =
      eval_sum_elim_eq_algebra_map_mul (Sum.inl π) := by
    intro π
    refine finset_sum_character_congr_1 fun i _ => ?_
    show (J (PrimeMeasure_12.pair_coordinate e π i)).Y _ = (J (PrimeMeasure_12.pair_coordinate e π i)).Y (sequence_index_bound (PrimeMeasure_12.pair_coordinate e π i))
    congr 1
    funext o
    fin_cases i
    · exact (endpoint_order_condition.system_estimate_up PrimeMeasure_12.variable_change_equiv u _ ()).trans (endpoint_order_condition.system_estimate_up e u (V o) π).symm
    · exact (endpoint_order_condition.box_update_apply_of_inactive PrimeMeasure_12.variable_change_equiv u _ 1 h_lt_901).trans
        (endpoint_order_condition.box_update_apply_of_inactive e u (V o) (e.lo π) (h_loc_23980 π)).symm
  have h_loc_21394 : ∀ i, (J (e (Sum.inr i))).Y (fun o => combine_residue_families_1 (B' o) (Z o) (e (Sum.inr i))) = eval_sum_elim_eq_algebra_map_mul (Sum.inr i) := by
    intro i
    show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y (sequence_index_bound (e (Sum.inr i)))
    congr 1
    funext o
    exact (endpoint_order_condition.box_update_apply_of_inactive e u (V o) (e (Sum.inr i)) (h_loc_2142 i)).symm
  have h_loc_16125 : ∀ π, siegel_uniformization_1 fun o => combine_residue_families_1 (fun i => B' o (PrimeMeasure_12.pair_coordinate e π i))
      (fun i => Z o (PrimeMeasure_12.pair_coordinate e π i)) := fun π =>
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := fun i => Q (PrimeMeasure_12.pair_coordinate e π i))
      (N := fun i => N (PrimeMeasure_12.pair_coordinate e π i))) _ (PrimeMeasure_12.uniformization_reindex_1 e h_mem_481 π)
  have h_ne_5 := (joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun ω α => V ω α from hV)).1
  have hx : ∀ k, (eval_sum_elim_eq_algebra_map_mul k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ PrimeLocalAnalysis.bou_100 (h_loc_24608 k) (eval_sum_elim_eq_algebra_map_mul k) := by
    intro k
    cases k with
    | inl π =>
      rw [← h_loc_20923 π]
      refine ⟨Inv_100.mean _ _ (h_loc_16125 π), (Inv_100.fix _ _ (h_loc_16125 π)).mono ?_⟩
      intro ω ω' h
      have h' : ((fun i => B' ω (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω (PrimeMeasure_12.pair_coordinate e π i))) =
        ((fun i => B' ω' (PrimeMeasure_12.pair_coordinate e π i)), (fun i => Z ω' (PrimeMeasure_12.pair_coordinate e π i))) := h
      simp only [Prod.mk.injEq] at h'
      show combine_residue_families_1 _ _ = combine_residue_families_1 _ _
      rw [h'.1, h'.2]
    | inr i =>
      rw [← h_loc_21394 i]
      refine ⟨Inv_100.mean _ _ (h_ne_5 _), (Inv_100.fix _ _ (h_ne_5 _)).mono ?_⟩
      intro ω ω' h
      have h' : (B' ω (e (Sum.inr i)), Z ω (e (Sum.inr i))) = (B' ω' (e (Sum.inr i)), Z ω' (e (Sum.inr i))) := h
      simp only [Prod.mk.injEq] at h'
      show combine_residue_families_1 (B' ω) (Z ω) (e (Sum.inr i)) = combine_residue_families_1 (B' ω') (Z ω') (e (Sum.inr i))
      simp only [combine_residue_families_1, h'.1, h'.2]
  have hy : ∀ k, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (matrix_reindex_condition k)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ PrimeLocalAnalysis.bou_100 (h_loc_24608 k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (matrix_reindex_condition k)) :=
    fun k => ⟨(w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_7237 k))).1, (bounded_parameter_set_of_loc (h_loc_7237 k)).mono (h_loc_20350 k)⟩
  obtain ⟨-, -, hip⟩ := com_125.filtration_estimate_of_indep h_loc_3096 hx hy
  rw [h_loc_11213, hreg, h_le_6850, hip, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun π _ => by rw [h_loc_20923 π]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [h_loc_21394 i]; rfl

end ExtendedRiemannHypothesis_1.ResidueCountLowerBound
