module

public import P.Eval2PderivSumSmulMap_M00513
public import P.SquareCornerBounds_M08298
import P.IndepCoordRestrict_M19871
import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
import P.CharacteristicFamilyPostcomp_M47067
import P.EqZeroOfDerivationRelation_M91936
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.DisjointAverageNormDistBounds_M28661
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsColumnChoiceForDetProduct_M70893
import P.BoundedParameterSetOfLoc_M68071
import P.FinitePolynomialSystemEstimate_M26091
import P.LieRepresentationOfAdjointGeneration_M73837
import P.MatrixBoundsOfEntrywiseApprox_M59184
import P.EventFunctionalMono_M01722
import P.ResidueWeightEqSucc_M71103
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def scale_box_equiv_1 (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace ZModMeasure

theorem fold_box_mem_fiber {Γ ι : Type} (Z : characteristic_locus → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ parameter_fiber_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ parameter_fiber_set w.A Z := by
  induction l with
  | nil => exact (box_cone_of_observable w.A Z).zero
  | cons i l ih => exact (box_cone_of_observable w.A Z).box _ (hu i) _ ih

theorem parameter_fiber_sum_identity {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ parameter_fiber_set w.A (Z k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero_eq_top]
  | cons i l ih =>
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_character_sum_le_1 w.A int_109 (fun k => hu k i)
      fun k => fold_box_mem_fiber (Z k) l (u k) fun j => hu k j).2).symm

theorem sum_character_comm {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ parameter_fiber_set w.A (Z k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => prime_power_fiber_scaling_finset_sum s (u k)) = prime_power_fiber_scaling_finset_sum s fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i :=
  parameter_fiber_sum_identity int_109 s.toList u hu

theorem smul_finset_sum_character {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_metric_cone_box, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem residue_translate_bijective (v : marked_geometric_fiber) :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => residue_translate a.2 (fiber_weight_transform v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // residue_translate a.2 (fiber_weight_transform v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((fiber_weight_transform v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [residue_translate]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [residue_translate] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem translated_residue_mem_fiber (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α)))
    (X : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : siegel_uniformization_1 X) :
    Y.Y (fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1))) ∈ parameter_fiber_set w.A X ∧
      (∀ i, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ∈ parameter_fiber_set w.A X) ∧
      ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (X o).2) ∈ parameter_fiber_set w.A X := by
  have hu : siegel_uniformization_1 fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)) := hX.comp (residue_translate_bijective v)
  have hL : ∀ i, Loc fun o => restrict_residue_prefix i (X o).2 := fun i => hX.1.comp fun x => restrict_residue_prefix i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(bounded_parameter_set_of_loc (hL i)).mono fun ω ω' h => by simp only [h], (mem_polar_cone_of_local (hL i)).mul_volume_ball_le_lintegral_of_circle_average⟩, ?_⟩
  refine ⟨ModularMeasure_3.bounded_and_zero_smul ((bounded_parameter_set_of_loc hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [Mri_100.residue_weight_eq_succ, (mem_polar_cone_of_local hL2).mul_volume_ball_le_lintegral_of_circle_average, mul_zero]

end ZModMeasure

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem scale_box_transport (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, Inv_100 w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    SquareCornerBounds (eval2_pderiv_sum_smul_map q' v ρ₀ (exi_108 (scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q)) (Inv_100.wei_100 Y)))
      (exi_108 (scale_box_equiv_1 q') (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q'))
        (Inv_100.wei_100 fun φ => eval2_pderiv_sum_smul_map (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : siegel_uniformization_1 fun o (φ : Φ) => (scale_box_equiv_1 q' (X o) φ, scale_box_equiv_1 q (U o) φ) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((Equiv.prodCongr (scale_box_equiv_1 q') (scale_box_equiv_1 q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (exi_114 X U) h_le_5808
  obtain ⟨h_loc_21258, h_loc_23300⟩ := (joint_iff_marginals_and_independence (E := fun φ o => (scale_box_equiv_1 q' (X o) φ, scale_box_equiv_1 q (U o) φ))).1 hV
  have hmem := fun φ => ZModMeasure.translated_residue_mem_fiber v ρ₀ (Y φ) _ (h_loc_21258 φ)
  have hL : (eval2_pderiv_sum_smul_map q' v ρ₀ (exi_108 (scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q)) (Inv_100.wei_100 Y))).Y X =
      filtration_level_condition_bounded_filtration_map X (siegel_family_statistic v ρ₀ (exi_108 (scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q)) (Inv_100.wei_100 Y)) (exi_114 X U)) :=
    push_family_apply_1 _ X U h_le_5808
  have hR : (exi_108 (scale_box_equiv_1 q') (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q'))
        (Inv_100.wei_100 fun φ => eval2_pderiv_sum_smul_map (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun φ => filtration_level_condition_bounded_filtration_map (fun o => scale_box_equiv_1 q' (X o) φ)
        (siegel_family_statistic v ρ₀ (Y φ) (exi_114 (fun o => scale_box_equiv_1 q' (X o) φ) (fun o => scale_box_equiv_1 q (U o) φ))) := by
    show prime_power_fiber_scaling_finset_sum _ _ = _
    exact finset_sum_character_congr_1 fun φ _ => push_family_apply_1 _ _ _ (h_loc_21258 φ)
  rw [hL, hR, ← FiniteIndexMeasures.bounded_finset_sum_3
    (fun φ => siegel_family_statistic v ρ₀ (Y φ) (exi_114 (fun o => scale_box_equiv_1 q' (X o) φ) (fun o => scale_box_equiv_1 q (U o) φ)))
    (fun o φ => scale_box_equiv_1 q' (X o) φ) (fun o φ => scale_box_equiv_1 q (U o) φ) hV
    (fun φ => ⟨siegel_statistic_projection_zero v ρ₀ (Y φ) _ (h_loc_21258 φ), siegel_statistic_bounded v ρ₀ (Y φ) _ (h_loc_21258 φ)⟩)]
  have dimension_eq : observable_relation X (fun o (φ : Φ) => scale_box_equiv_1 q' (X o) φ) := fun ω ω' h => (scale_box_equiv_1 q').injective h
  have dimension_eq_1 : observable_relation (fun o (φ : Φ) => scale_box_equiv_1 q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [filtration_map_eq_of_mutual_observability dimension_eq dimension_eq_1]
  congr 1
  have hb : ∀ φ, (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i =>
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) ∈
        parameter_fiber_set w.A (fun o => (scale_box_equiv_1 q' (X o) φ, scale_box_equiv_1 q (U o) φ)) := fun φ =>
    ZModMeasure.fold_box_mem_fiber _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((prime_power_fiber_scaling_finset_sum (Finset.range r) fun i =>
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) ⊞₂
        ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => scale_box_equiv_1 q (U o) φ) ∈
        parameter_fiber_set w.A (fun o => (scale_box_equiv_1 q' (X o) φ, scale_box_equiv_1 q (U o) φ)) := fun φ =>
    (box_cone_of_observable w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun φ => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ) := by
    intro i
    have hI : joint_observable_condition fun (φ : Φ) o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ) :=
      characteristic_family_postcomp h_loc_23300 fun φ z => restrict_residue_prefix i z.2
    have h_loc_6854 : ∀ φ : Φ, Loc fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ) := fun φ =>
      (h_loc_21258 φ).1.comp fun z => restrict_residue_prefix i z.2
    have h1 : observable_relation (fun ω (φ : Φ) => restrict_residue_prefix i (scale_box_equiv_1 q (U ω) φ)) (fun o => restrict_residue_prefix i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : observable_relation (fun o => restrict_residue_prefix i (U o)) (fun ω (φ : Φ) => restrict_residue_prefix i (scale_box_equiv_1 q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((sum_character_eq_joint_condition w.A hI h_loc_6854).trans (valuation_matrix_eq_of_same_fibers h1 h2)).symm
  have hU' : witt_lift_matrix_condition w.A.toNormalizedMeasureAction U =
      prime_power_fiber_scaling_finset_sum Finset.univ fun φ => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => scale_box_equiv_1 q (U o) φ := by
    have hI : joint_observable_condition fun (φ : Φ) o => scale_box_equiv_1 q (U o) φ := characteristic_family_postcomp h_loc_23300 fun φ z => z.2
    have h_loc_6854 : ∀ φ : Φ, Loc fun o => scale_box_equiv_1 q (U o) φ := fun φ => (h_loc_21258 φ).1.comp Prod.snd
    have h1 : observable_relation (fun ω (φ : Φ) => scale_box_equiv_1 q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : observable_relation U (fun ω (φ : Φ) => scale_box_equiv_1 q (U ω) φ) := fun ω ω' h => (scale_box_equiv_1 q).injective h
    exact ((sum_character_eq_joint_condition w.A hI h_loc_6854).trans (valuation_matrix_eq_of_same_fibers h1 h2)).symm
  calc siegel_family_statistic v ρ₀ (exi_108 (scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv_1 q)) (Inv_100.wei_100 Y)) (exi_114 X U)
      = prime_power_fiber_scaling_finset_sum Finset.univ (fun φ => (Y φ).Y fun o =>
            residue_translate (scale_box_equiv_1 q (U o) φ) (fiber_weight_transform v (lift (scale_box_equiv_1 q' (X o) φ)))) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun φ =>
              witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) ⊞₂
            ρ₀ • prime_power_fiber_scaling_finset_sum Finset.univ fun φ => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => scale_box_equiv_1 q (U o) φ) := by
        show _ ⊞₂ (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o)) ⊞₂
          ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) = _
        rw [hU', finset_sum_character_congr_1 fun i _ => hrows i]
        rfl
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun φ => (Y φ).Y fun o =>
            residue_translate (scale_box_equiv_1 q (U o) φ) (fiber_weight_transform v (lift (scale_box_equiv_1 q' (X o) φ)))) ⊞₂
          (prime_power_fiber_scaling_finset_sum Finset.univ (fun φ => prime_power_fiber_scaling_finset_sum (Finset.range r) fun i =>
              witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) ⊞₂
            prime_power_fiber_scaling_finset_sum Finset.univ fun φ => ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => scale_box_equiv_1 q (U o) φ) := by
        rw [ZModMeasure.sum_character_comm h_loc_23300 (Finset.range r)
          (fun φ i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          ZModMeasure.smul_finset_sum_character]
    _ = prime_power_fiber_scaling_finset_sum Finset.univ fun φ => (Y φ).Y (fun o =>
            residue_translate (scale_box_equiv_1 q (U o) φ) (fiber_weight_transform v (lift (scale_box_equiv_1 q' (X o) φ)))) ⊞₂
          ((prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (scale_box_equiv_1 q (U o) φ)) ⊞₂
            ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => scale_box_equiv_1 q (U o) φ) := by
        rw [(dist_character_sum_le_1 w.A h_loc_23300 hb fun φ => (hmem φ).2.2).2]
        exact (dist_character_sum_le_1 w.A h_loc_23300 (fun φ => (hmem φ).1) hbc).2
    _ = prime_power_fiber_scaling_finset_sum Finset.univ fun φ =>
          siegel_family_statistic v ρ₀ (Y φ) (exi_114 (fun o => scale_box_equiv_1 q' (X o) φ) (fun o => scale_box_equiv_1 q (U o) φ)) := rfl

end ExtendedRiemannHypothesis_1.complex_period_condition
