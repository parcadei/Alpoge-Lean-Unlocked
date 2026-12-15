module
public import P.SumEqZeroOfMomentsEqZero_M24467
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

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def residue_fst (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem padic_coefficient_modulus (n m : ℕ) [NeZero n] [NeZero m] : padic_coefficient_condition (residue_fst n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // residue_fst n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [residue_fst]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [residue_fst] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def prod_invariant_siegel_family (lam c : ℝ≥0) (F : ∀ α, Inv_100 w (ZMod (q α))) (G : ∀ α, Inv_100 w (ZMod (q' α))) (α : σ) :
    Inv_100 w (ZMod (q α) × ZMod (q' α)) :=
  square_corner_bounds_map lam Prod.snd
    (add (exi_108 (residue_fst (q α) (q' α)) (padic_coefficient_modulus (q α) (q' α)) (F α))
      (exi_108 Prod.snd snd_projection_condition (Inv_100.smul c (G α))))

private theorem weighted_product_eval (lam c : ℝ≥0) (F : ∀ α, Inv_100 w (ZMod (q α))) (G : ∀ α, Inv_100 w (ZMod (q' α)))
    (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : siegel_uniformization_1 V) :
    (residue_product_family lam c (Inv_100.wei_100 F) (Inv_100.wei_100 G)).Y V =
      (exi_108 (prod_fun_equiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (FiniteIndexData.uniform_fibers_of_equiv _)
        (Inv_100.wei_100 (prod_invariant_siegel_family lam c F G))).Y V := by
  have hW : siegel_uniformization_1 fun o α => ((V o).1 α, (V o).2 α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hV prod_fun_equiv
  obtain ⟨h_le_4685, h_integrable_60⟩ := joint_iff_marginals_and_independence.1 hW
  have hU : siegel_uniformization_1 fun o α => (V o).2 α := FiniteMeasureModels.uniformization_right (E := fun o => (V o).1) hV
  obtain ⟨hlo_105, h_loc_24473⟩ := joint_iff_marginals_and_independence.1 hU
  have hS : ∀ α, siegel_uniformization_1 fun o => residue_fst (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    uniformization_comp_1 (padic_coefficient_modulus (q α) (q' α)) _ (h_le_4685 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (residue_fst (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono ((G α).fix _ (hlo_105 α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (hlo_105 α)⟩
  have hu : ∀ α, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2 α) ∈
      parameter_fiber_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (hlo_105 α).1) (fun ω ω' h => congrArg Prod.snd h), projection_coloring_eq_zero_2 _ (hlo_105 α).1⟩
  have hC := fun α => box_cone_of_observable w.A (fun o => ((V o).1 α, (V o).2 α))
  have h_loc_24323 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2 α) :=
    (sum_character_eq_joint_condition w.A h_loc_24473 fun α => (hlo_105 α).1).symm
  show ((prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) = _
  rw [h_loc_24323, PrimeLocalAnalysis.smul_finset_sum_character, PrimeLocalAnalysis.smul_finset_sum_character,
    (dist_character_sum_le_1 w.A h_integrable_60 ha fun α => (hC α).smul c _ (hg α)).2,
    (dist_character_sum_le_1 w.A h_integrable_60 (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem uniform_lift_dist_bound (lam c : ℝ≥0) {F H : ∀ α, Inv_100 w (ZMod (q α))} {G : ∀ α, Inv_100 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : characteristic_locus → ZMod (q α)) (X' : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 (fun o => (Z o, X' o)) →
      dist (filtration_level_condition_bounded_filtration_map Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) ((H α).Y Z) ≤ e α) :
    SquareCornerBounds (push (residue_product_family lam c (Inv_100.wei_100 F) (Inv_100.wei_100 G))) (Inv_100.wei_100 H) (√(∑ α, e α ^ 2)) := by
  have h_loc_12400 : ∀ X : characteristic_locus → (∀ α, ZMod (q α)), siegel_uniformization_1 X →
      (push (residue_product_family lam c (Inv_100.wei_100 F) (Inv_100.wei_100 G))).Y X =
        (Inv_100.wei_100 fun α => push (prod_invariant_siegel_family lam c F G α)).Y X := by
    intro X hX
    rw [← push_weighted_product_apply (prod_invariant_siegel_family lam c F G) X hX]
    show siegel_family_projection _ X = siegel_family_projection _ X
    unfold siegel_family_projection
    split_ifs with hU
    · rw [weighted_product_eval lam c F G _ hU.choose_spec]
    · rfl
  have h_loc_19040 : ∀ α, SquareCornerBounds (push (prod_invariant_siegel_family lam c F G α)) (H α) (e α) := by
    intro α Z int_109
    obtain ⟨X', hX', h_loc_10636⟩ := exists_independent_subset_rank_bound (ZMod (q' α)) int_109.1
    have h_loc_11117 : siegel_uniformization_1 (exi_114 Z X') := uniform_pair_iff.2 ⟨int_109, hX', h_loc_10636.symm⟩
    rw [push_family_apply_1 _ Z X' h_loc_11117]
    exact h α Z X' h_loc_11117
  intro X hX
  rw [h_loc_12400 X hX]
  exact SquareCornerBounds.wei_100 h_loc_19040 X hX

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6
