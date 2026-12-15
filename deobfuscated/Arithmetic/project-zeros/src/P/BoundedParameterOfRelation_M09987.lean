module
public import P.SquareCornerBounds_M08298
import P.ExistsUniformAdjointResidualBound_M84161
import P.EventFunctionalMono_M01722
import P.PairingSingletonEqIntegral_M94734
import P.ExistsMaximalIdealOfValuation_M89781
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsColumnChoiceForDetProduct_M70893
import P.BoundedParameterSetOfLoc_M68071
import P.MatrixFamilyPairingComm_M10674
import P.FinsetSumCharacterCongr_M94857
import P.FiniteRangeComparison_M77547
import P.ObservableRelationCombine_M20625
import P.ExistsBoundedIndexSpanningFamily_M22129
import P.SumCharacterEqJointCondition_M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularLogBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem bounded_parameter_of_relation {Θ Λ : Type} {Y : characteristic_locus → Θ} {Z : characteristic_locus → Λ} (h : observable_relation Y Z) {u : w.A.M.F}
    (hu : bou_100 Y u) : bou_100 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem probability_any_carry_le {A : characteristic_locus → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : characteristic_locus → ∀ α, ZMod (q'' α)} (hA : siegel_uniformization_1 A) (hI : Indep A D) :
    (thi_100 fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (com_125.measure_finset_union_le_sum Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have h_le_2083 : siegel_uniformization_1 fun ω => A ω α := ((joint_iff_marginals_and_independence (E := fun α ω => A ω α)).1 hA).1 α
  have h_integrable_91 : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (ResidueSums.event_functional_mono fun ω hω => ?_) (measure_lift_add_error_le h_le_2083 h_integrable_91 hV)
  intro heq
  simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem dist_le_of_rare_disagreement {Γ Δ : Type} [Fintype Γ] {D : characteristic_locus → Δ} {C₁ C₂ : characteristic_locus → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (thi_100 fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C₁)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C₂)) ≤ 2 * int_to_lex_product τ h := by
  have h_loc_16244 : Loc (exi_114 D C₁) := ResidueSums.loc_map_two hD h₁ Prod.mk
  have h_loc_9389 : Loc (exi_114 D C₂) := ResidueSums.loc_map_two hD h₂ Prod.mk
  have hP : Loc (exi_114 (exi_114 D C₁) (exi_114 D C₂)) := ResidueSums.loc_map_two h_loc_16244 h_loc_9389 Prod.mk
  have e1 : H (exi_114 (exi_114 D C₁) (exi_114 D C₂)) = H (exi_114 C₁ (exi_114 D C₂)) :=
    entropy_eq_of_mutual_observability_1 hP (ResidueSums.loc_map_two h₁ h_loc_9389 Prod.mk)
      (fun ω ω' he => by
        simp only [exi_114, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [exi_114, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (exi_114 (exi_114 D C₁) (exi_114 D C₂)) = H (exi_114 C₂ (exi_114 D C₁)) :=
    entropy_eq_of_mutual_observability_1 hP (ResidueSums.loc_map_two h₂ h_loc_16244 Prod.mk)
      (fun ω ω' he => by
        simp only [exi_114, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [exi_114, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have exh_100 : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have shifted_commutator_sandwich_eq_zero := entropy_bound_of_frame_error h₁ h_loc_9389 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr exh_100
  have h_loc_18042 : (thi_100 fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have mul_106 := entropy_bound_of_frame_error h₂ h_loc_16244 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ h_loc_18042 exh_100
  rw [← e1] at shifted_commutator_sandwich_eq_zero
  rw [← e2] at mul_106
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ h := Real.sqrt_nonneg _
  have s1 : √(H (exi_114 (exi_114 D C₁) (exi_114 D C₂)) - H (exi_114 D C₂)) ≤ int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt shifted_commutator_sandwich_eq_zero).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have s2 : √(H (exi_114 (exi_114 D C₁) (exi_114 D C₂)) - H (exi_114 D C₁)) ≤ int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt mul_106).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have hd := prime_power_shift_estimate (W := w.A.toNormalizedMeasureAction) h_loc_16244 h_loc_9389
  linarith

theorem residue_lift_comparison_1 (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => combine_residue_families_1 a d) (exists_algebraically_closed_lift ρ q' y)
      (Inv_100.wei_100 fun α => (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w (ZMod (q'' α))))
      (2 * ρ * int_to_lex_product (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D h_arg_10867 => ?_⟩
  · have := congrFun he α
    simp only [combine_residue_families_1] at this
    exact add_right_cancel this
  · funext α
    simp [combine_residue_families_1]
  obtain ⟨h_loc_504, h_loc_14607, h_arg_8206⟩ := uniform_pair_iff.1 h_arg_10867
  obtain ⟨C, h_loc_20016, h_loc_17455⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) h_arg_10867.1
  have hT : siegel_uniformization_1 fun o => (C o, (A o, D o)) := uniform_pair_iff.2 ⟨h_loc_20016, h_arg_10867, h_loc_17455⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have pol_110 : siegel_uniformization_1 fun o => ((A o, C o), D o) := FiniteMeasureModels.siegel_uniformization_comp_equiv hT e1
  obtain ⟨hAC, -, h_arg_421⟩ := uniform_pair_iff.1 pol_110
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((combine_residue_families_1 p.2.1 p.2.2,
        fun α => combine_residue_families_1 p.1 p.2.1 α - ((combine_residue_families_1 p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [combine_residue_families_1]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [combine_residue_families_1] }
  let spe_100 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (combine_residue_families_1 p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [combine_residue_families_1]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [combine_residue_families_1] }
  set B : characteristic_locus → ∀ α, ZMod (q α) := fun o => combine_residue_families_1 (C o) (A o) with hB
  set A' : characteristic_locus → ∀ α, ZMod (q' α) := fun o => combine_residue_families_1 (A o) (D o) with hA'
  set C' : characteristic_locus → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : characteristic_locus → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have polynomial_relation_iff : siegel_uniformization_1 fun o => ((A' o, C' o), D o) := FiniteMeasureModels.siegel_uniformization_comp_equiv hT e2
  obtain ⟨h_arg_3613, -, h_arg_11860⟩ := uniform_pair_iff.1 polynomial_relation_iff
  have combined_bound_eq : siegel_uniformization_1 fun o => (B o, (A o, D o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv hT spe_100
  have h_ne_zero_1238 : siegel_uniformization_1 B := (uniform_pair_iff.1 combined_bound_eq).1
  have h_loc_11558 : siegel_uniformization_1 C' := (uniform_pair_iff.1 h_arg_3613).2.1
  have h_loc_20060 : Indep D (exi_114 A C) := h_arg_421.symm
  have h_loc_2937 : Indep D (exi_114 A' C') := h_arg_11860.symm
  have definable_polynomial_system : observable_relation C (exi_114 A C) := fun ω ω' h => (Prod.mk.inj h).2
  have transformed_component : observable_relation A (exi_114 A C) := fun ω ω' h => (Prod.mk.inj h).1
  have h_loc_10084 : observable_relation C' (exi_114 A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have h_loc_15632 : observable_relation A' (exi_114 A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have h_le_1179 : Indep D C := h_loc_20060.mono (fun _ _ h => h) definable_polynomial_system
  have h_loc_15909 : Indep D C' := h_loc_2937.mono (fun _ _ h => h) h_loc_10084
  have h_loc_24475 : (fun o => combine_residue_families_1 (C' o) (A' o)) = B := by
    funext o α
    simp [combine_residue_families_1, hC']
  have spec_sup_to_inverse : observable_relation B (exi_114 A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show combine_residue_families_1 (C ω) (A ω) = combine_residue_families_1 (C ω') (A ω')
    rw [h1, h2]
  have h_loc_13100 : observable_relation B (exi_114 A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun h_loc_24475 ω, ← congrFun h_loc_24475 ω']
    show combine_residue_families_1 (C' ω) (A' ω) = combine_residue_families_1 (C' ω') (A' ω')
    rw [h1, h2]
  have h_loc_14693 : (thi_100 fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (ResidueSums.event_functional_mono fun ω eva_108 => ?_) (probability_any_carry_le h_loc_504 h_arg_8206)
    by_contra hcon
    push Not at hcon
    apply eva_108
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have wed_100 : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [wed_100, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have h_loc_19260 : Loc C'' := ResidueSums.loc_map_two h_loc_20016.1 h_loc_14607.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have hlo_102 := dist_le_of_rare_disagreement (w := w) h_loc_14607.1 h_loc_19260 h_loc_11558.1 hs0 h_loc_14693 hcard
  have h_loc_17884 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C'') := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (Inv_100.wei_100 fun α => (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w (ZMod (q'' α)))).Y D with h_loc_20177
  have h_loc_138 : bou_100 D P := (Inv_100.wei_100 fun α => (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w (ZMod (q'' α)))).fix D h_loc_14607
  have h_loc_24690 : P.mul_volume_ball_le_lintegral_of_circle_average = 0 := (Inv_100.wei_100 fun α => (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w (ZMod (q'' α)))).mean D h_loc_14607
  have h_loc_19951 : P = ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction D := by
    have hpi := (joint_iff_marginals_and_independence (E := fun α o => D o α)).1 h_loc_14607
    show (prime_power_fiber_scaling_finset_sum Finset.univ fun α => ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => D o α)) = ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction D
    rw [← Ari_102.PrimeLocalAnalysis.smul_finset_sum_character, com_125.sum_character_eq_joint_condition (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := product_siegel_family_1 ρ q' y with hR
  have h_le_1793 : (exists_algebraically_closed_lift ρ q' y).Y A = filtration_level_condition_bounded_filtration_map A (R.Y (exi_114 A C)) := push_family_apply_1 R A C hAC
  have h_loc_9792 : (exists_algebraically_closed_lift ρ q' y).Y A' = filtration_level_condition_bounded_filtration_map A' (R.Y (exi_114 A' C')) := push_family_apply_1 R A' C' h_arg_3613
  have hu : R.Y (exi_114 A C) = y.Y B ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C := rfl
  have hu' : R.Y (exi_114 A' C') = y.Y B ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C' := by
    show y.Y (fun o => combine_residue_families_1 (C' o) (A' o)) ⊞₂ _ = _
    rw [h_loc_24475]
  have h_loc_4846 : bou_100 (exi_114 A C) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) :=
    bounded_parameter_of_relation definable_polynomial_system (Inv_100.bounded_parameter_set_smul_matrix (w := w) ρ C h_loc_20016)
  have h_loc_8023 : bou_100 (exi_114 A' C') (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C') :=
    bounded_parameter_of_relation h_loc_10084 (Inv_100.bounded_parameter_set_smul_matrix (w := w) ρ C' h_loc_11558)
  have h_loc_8052 : bou_100 (exi_114 A C) (y.Y B) := bounded_parameter_of_relation spec_sup_to_inverse (y.fix B h_ne_zero_1238)
  have h_loc_24449 : bou_100 (exi_114 A' C') (y.Y B) := bounded_parameter_of_relation h_loc_13100 (y.fix B h_ne_zero_1238)
  have e_1 : filtration_level_condition_bounded_filtration_map (exi_114 D A) (P ⊞₂ R.Y (exi_114 A C)) = P ⊞₂ filtration_level_condition_bounded_filtration_map A (R.Y (exi_114 A C)) :=
    filtration_map_independent_sum (W := w.A.toNormalizedMeasureAction) h_loc_20060 transformed_component (mem_polar_cone_of_action_eq_zero h_loc_24690) h_loc_138 (R.fix _ hAC)
  have e_2 : filtration_level_condition_bounded_filtration_map (exi_114 D A') (P ⊞₂ R.Y (exi_114 A' C')) = P ⊞₂ filtration_level_condition_bounded_filtration_map A' (R.Y (exi_114 A' C')) :=
    filtration_map_independent_sum (W := w.A.toNormalizedMeasureAction) h_loc_2937 h_loc_15632 (mem_polar_cone_of_action_eq_zero h_loc_24690) h_loc_138 (R.fix _ h_arg_3613)
  have h_loc_24305 : ∀ v : w.A.M.F, filtration_level_condition_bounded_filtration_map (exi_114 D A') v = filtration_level_condition_bounded_filtration_map (exi_114 D A) v := by
    refine filtration_map_eq_of_mutual_observability (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show combine_residue_families_1 (A ω) (D ω) = combine_residue_families_1 (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', combine_residue_families_1, h1] at this
      exact add_right_cancel this
  have hN := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) h_loc_20060 (mem_polar_cone_of_action_eq_zero h_loc_24690) h_loc_138 h_loc_4846 h_loc_8052).2
  have hN' := (indep_dist_and_assoc (W := w.A.toNormalizedMeasureAction) h_loc_2937 (mem_polar_cone_of_action_eq_zero h_loc_24690) h_loc_138 h_loc_8023 h_loc_24449).2
  calc dist ((exists_algebraically_closed_lift ρ q' y).Y A ⊞₂ P) ((exists_algebraically_closed_lift ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (exists_algebraically_closed_lift ρ q' y).Y A) (P ⊞₂ (exists_algebraically_closed_lift ρ q' y).Y A') := by
        rw [binary_sum_comm ((exists_algebraically_closed_lift ρ q' y).Y A), binary_sum_comm ((exists_algebraically_closed_lift ρ q' y).Y A')]
    _ = dist (filtration_level_condition_bounded_filtration_map (exi_114 D A) (P ⊞₂ R.Y (exi_114 A C))) (filtration_level_condition_bounded_filtration_map (exi_114 D A) (P ⊞₂ R.Y (exi_114 A' C'))) := by
        rw [h_le_1793, h_loc_9792, ← e_1, ← e_2, h_loc_24305]
    _ ≤ dist (P ⊞₂ R.Y (exi_114 A C)) (P ⊞₂ R.Y (exi_114 A' C')) := SiegelGeneratorStep.dist_filtration_map_le_2 _ _ _
    _ = dist ((P ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ⊞₂ y.Y B) ((P ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C') ⊞₂ y.Y B) := by
        rw [hu, hu', binary_sum_comm (y.Y B), binary_sum_comm (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) (P ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C') + dist (y.Y B) (y.Y B) :=
        MetricCone.dist_translate_scaled_sum _ _ _ _
    _ = ρ * dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C'')) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 D C')) := by
        rw [dist_self, add_zero, h_loc_19951, ← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box,
          ← (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_le_1179).1, ← (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_loc_15909).1,
          MetricCone.dist_smul_smul, h_loc_17884]
    _ ≤ ρ * (2 * int_to_lex_product (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left hlo_102 ρ.2
    _ = 2 * ρ * int_to_lex_product (∑ α, (q'' α : ℝ) / q' α) S := by ring

end ExtendedRiemannHypothesis_1.ModularLogBounds
