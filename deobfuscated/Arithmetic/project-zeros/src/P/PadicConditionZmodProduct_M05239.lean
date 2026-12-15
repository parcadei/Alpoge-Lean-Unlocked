module
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndepCoordRestrict_M21759
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def residue_pair_projection (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 + ((p.2.val : ℕ) : ZMod n)

private theorem padic_condition_zmod_product (n m : ℕ) [NeZero n] [NeZero m] : padic_coefficient_condition (residue_pair_projection n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // residue_pair_projection n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp [residue_pair_projection]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [residue_pair_projection] at h
        apply Subtype.ext
        apply Prod.ext
        · show c - ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def prod_invariant_siegel_family (θ : ℝ≥0) (F : ∀ α, Inv_100 w (ZMod (q α))) (α : σ) : Inv_100 w (ZMod (q α) × ZMod (q' α)) :=
  exists_annihilator_mod_principal 2 Prod.fst Prod.snd
    (square_corner_bounds_map θ Prod.snd (exi_108 (residue_pair_projection (q α) (q' α)) (padic_condition_zmod_product (q α) (q' α)) (F α)))

private theorem weighted_product_reindex_value (θ : ℝ≥0) (F : ∀ α, Inv_100 w (ZMod (q α)))
    (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : siegel_uniformization_1 V) :
    (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' (Inv_100.wei_100 F))).Y V =
      (exi_108 (prod_fun_equiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (FiniteIndexData.uniform_fibers_of_equiv _)
        (Inv_100.wei_100 (prod_invariant_siegel_family θ F))).Y V := by
  have hW : siegel_uniformization_1 fun o α => ((V o).1 α, (V o).2 α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hV prod_fun_equiv
  obtain ⟨h_le_4685, h_integrable_60⟩ := joint_iff_marginals_and_independence.1 hW
  have hX : siegel_uniformization_1 fun o α => (V o).1 α := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o => (V o).2) hV
  have hU : siegel_uniformization_1 fun o α => (V o).2 α := FiniteMeasureModels.uniformization_right (E := fun o => (V o).1) hV
  obtain ⟨h_loc_20584, h_loc_15161⟩ := joint_iff_marginals_and_independence.1 hX
  obtain ⟨hlo_105, h_loc_24473⟩ := joint_iff_marginals_and_independence.1 hU
  have hS : ∀ α, siegel_uniformization_1 fun o => residue_pair_projection (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    uniformization_comp_1 (padic_condition_zmod_product (q α) (q' α)) _ (h_le_4685 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α))) ∈
      parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (residue_pair_projection (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hu : ∀ α, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2 α) ∈
      parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (hlo_105 α).1) (fun ω ω' h => congrArg Prod.snd h), projection_coloring_eq_zero_2 _ (hlo_105 α).1⟩
  have hx : ∀ α, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1 α) ∈
      parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (h_loc_20584 α).1) (fun ω ω' h => congrArg Prod.fst h), projection_coloring_eq_zero_2 _ (h_loc_20584 α).1⟩
  have hC := fun α => box_cone_of_observable w.A (fun o => ((V o).1 α, (V o).2 α))
  have h_loc_24323 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2 α) :=
    (sum_character_eq_joint_condition w.A h_loc_24473 fun α => (hlo_105 α).1).symm
  have h_mem_1992 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1 α) :=
    (sum_character_eq_joint_condition w.A h_loc_15161 fun α => (h_loc_20584 α).1).symm
  have hP : siegel_uniformization_1 fun o => prod_fun_equiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)) (V o) := hW
  show mat_100 w.A.toNormalizedMeasureAction 2 _ = (Inv_100.wei_100 fun α => global_bound_of_projective_image 2 _).Y _
  rw [← projective_image_product_apply 2 _ _ hP]
  show mat_100 w.A.toNormalizedMeasureAction 2 _ = mat_100 w.A.toNormalizedMeasureAction 2 _
  congr 1
  show ((prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α)))) ⊞₂
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) ⊞₂
      (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) = _
  rw [h_loc_24323, h_mem_1992, PrimeLocalAnalysis.smul_finset_sum_character, PrimeLocalAnalysis.smul_finset_sum_character, PrimeLocalAnalysis.smul_finset_sum_character,
    (dist_character_sum_le_1 w.A h_integrable_60 ha fun α => (hC α).smul θ _ (hu α)).2,
    (dist_character_sum_le_1 w.A h_integrable_60 (fun α => (hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α)))
      fun α => (hC α).smul 2 _ (hx α)).2,
    (dist_character_sum_le_1 w.A h_integrable_60 (fun α => (hC α).box _ ((hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α))) _
      ((hC α).smul 2 _ (hx α))) fun α => (hC α).smul 2 _ (hu α)).2]
  rfl

theorem joint_uniformization_distance_bound (θ : ℝ≥0) {F G : ∀ α, Inv_100 w (ZMod (q α))} {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : characteristic_locus → ZMod (q α)) (X' : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 (fun o => (Z o, X' o)) →
      dist (filtration_level_condition_bounded_filtration_map Z (mat_100 w.A.toNormalizedMeasureAction 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
          (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X'))) ((G α).Y Z) ≤ e α) :
    SquareCornerBounds (square_corner_bounds_lift θ q' (Inv_100.wei_100 F)) (Inv_100.wei_100 G) (√(∑ α, e α ^ 2)) := by
  have h_loc_12400 : ∀ X : characteristic_locus → (∀ α, ZMod (q α)), siegel_uniformization_1 X →
      (square_corner_bounds_lift θ q' (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun α => push (prod_invariant_siegel_family (q' := q') θ F α)).Y X := by
    intro X hX
    rw [← push_weighted_product_apply (prod_invariant_siegel_family (q' := q') θ F) X hX]
    show siegel_family_projection _ X = siegel_family_projection _ X
    unfold siegel_family_projection
    split_ifs with hU
    · rw [weighted_product_reindex_value θ F _ hU.choose_spec]
    · rfl
  have h_loc_19040 : ∀ α, SquareCornerBounds (push (prod_invariant_siegel_family (q' := q') θ F α)) (G α) (e α) := by
    intro α Z int_109
    obtain ⟨X', hX', h_loc_10636⟩ := exists_independent_subset_rank_bound (ZMod (q' α)) int_109.1
    have h_loc_11117 : siegel_uniformization_1 (exi_114 Z X') := uniform_pair_iff.2 ⟨int_109, hX', h_loc_10636.symm⟩
    rw [push_family_apply_1 _ Z X' h_loc_11117]
    exact h α Z X' h_loc_11117
  intro X hX
  rw [h_loc_12400 X hX]
  exact SquareCornerBounds.wei_100 h_loc_19040 X hX

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
