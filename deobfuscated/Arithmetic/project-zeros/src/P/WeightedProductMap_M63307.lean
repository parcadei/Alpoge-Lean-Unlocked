module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
import P.ExistsBoundAfterMatrixMap_M59365
import P.IndepCoordRestrict_M21759
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.BoundedParameterSetOfLoc_M68071
import P.ExistsMaximalIdealOfValuation_M89781
import P.ExistsUniformTraceBound_M17797
import P.SumCharacterEqJointCondition_M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem padic_condition_add_val (q q' : ℕ) [NeZero q] [NeZero q'] :
    padic_coefficient_condition fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem centered_coordinate_family_bound {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, characteristic_locus → Γ α} (hW : joint_observable_condition W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, bou_100 (W α) (u α) ∧ (u α).mul_volume_ball_le_lintegral_of_circle_average = 0) (wed_100 : ∀ α, bou_100 (W α) (v α) ∧ (v α).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ u ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ v = prime_power_fiber_scaling_finset_sum Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, BoxCone {y : w.A.M.F | bou_100 (W α) y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0} := fun α =>
    { zero := ⟨(box_cone_and_is_closed_of_bounded_parameters (W α)).1.zero, Mri_100.projection_eq_zero_of_galois⟩
      smul := fun c x hx => ⟨(box_cone_and_is_closed_of_bounded_parameters (W α)).1.smul c x hx.1, by rw [Mri_100.residue_weight_eq_succ, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(box_cone_and_is_closed_of_bounded_parameters (W α)).1.box x hx.1 y hy.1, by rw [Mri_100.filtration_sum_projection, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : characteristic_locus => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (thi_100 fun ω => (fun α => W α ω) = c ∧ (fun _ : characteristic_locus => ()) ω = z) = thi_100 fun ω => (fun α => W α ω) = c :=
      FiniteMeasureModels.frame_matrix_congr (fun ω => by simp)
    have h2 : (thi_100 fun ω : characteristic_locus => (fun _ : characteristic_locus => ()) ω = z) = 1 :=
      FiniteMeasureModels.probability_eq_one_of_forall (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) (Z' := fun _ : characteristic_locus => ()) hW hI hK
    (fun α x hx => ⟨mem_polar_cone_of_action_eq_zero hx.2, hx.1⟩) (x := u) (x' := v) hu wed_100 (y := 0) (y' := 0)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.zero) ((box_cone_and_is_closed_of_bounded_parameters _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem weighted_product_map {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, Inv_100 w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : characteristic_locus → ∀ α, Γ α) (hV : siegel_uniformization_1 V)
    (hφ : joint_observable_condition fun α o => φ α (V o α)) :
    (Inv_100.wei_100 fun α => square_corner_bounds_map ρ (φ α) (K α)).Y V =
      (Inv_100.wei_100 K).Y V ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o α => φ α (V o α)) := by
  obtain ⟨h_loc_21258, h_ne_5⟩ := (joint_iff_marginals_and_independence (E := fun α o => V o α)).1 hV
  have h_loc_16346 : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← com_125.sum_character_eq_joint_condition w.A hφ h_loc_16346, PrimeLocalAnalysis.smul_finset_sum_character]
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ α (V o α)) = _
  rw [← centered_coordinate_family_bound (W := fun α o => V o α) h_ne_5 hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (h_loc_21258 α), (K α).mean _ (h_loc_21258 α)⟩
  · intro α
    refine ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.smul ρ _ (bou_100.mono (bounded_parameter_set_of_loc (h_loc_16346 α)) (FiniteMeasureModels.observable_relation_comp_1 _ _)), ?_⟩
    rw [Mri_100.residue_weight_eq_succ, projection_coloring_eq_zero_2 _ (h_loc_16346 α), mul_zero]

end Pi

section Split

def extend_siegel_family_1 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : Inv_100 w (ZMod q)) : Inv_100 w (ZMod q × ZMod q') :=
  square_corner_bounds_map θ Prod.snd (exi_108 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (padic_condition_add_val q q') F)

def extend_siegel_family_2 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : Inv_100 w (ZMod q)) : Inv_100 w (ZMod q × ZMod q') :=
  global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_siegel_family_1 (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem uniform_residue_distance_bound_1 (θ : ℝ≥0) {F G : ∀ α, Inv_100 w (ZMod (q α))} {H : ∀ α, Inv_100 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : characteristic_locus → ZMod (q α)) (X' : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 (fun o => (Z o, X' o)) →
      dist (mat_100 w.A.toNormalizedMeasureAction θ (mat_100 w.A.toNormalizedMeasureAction 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
          (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ⊞₂
          θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    SquareCornerBounds (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' (Inv_100.wei_100 F)))))
      (Inv_100.box (Inv_100.wei_100 G) (Inv_100.wei_100 H)) (√(∑ α, e α ^ 2)) := by
  have hN : SquareCornerBounds (Inv_100.wei_100 fun α => extend_siegel_family_2 (q' := q' α) θ (F α)) (Inv_100.wei_100 fun α => Inv_100.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    SquareCornerBounds.wei_100 fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have h_loc_11380 : siegel_uniformization_1 fun o => prod_fun_equiv (V o) := uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv prod_fun_equiv) V hV
  obtain ⟨h_loc_21245, h_integrable_60⟩ := (joint_iff_marginals_and_independence (E := fun α o => prod_fun_equiv (V o) α)).1 h_loc_11380
  have int_109 : siegel_uniformization_1 fun o => (V o).1 := uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition V hV
  have hX : siegel_uniformization_1 fun o => (V o).2 := uniformization_comp_1 FiniteIndexData.snd_projection_condition V hV
  obtain ⟨h_loc_10422, h_loc_5685⟩ := (joint_iff_marginals_and_independence (E := fun α o => (V o).1 α)).1 int_109
  obtain ⟨h_loc_2770, h_loc_15161⟩ := (joint_iff_marginals_and_independence (E := fun α o => (V o).2 α)).1 hX
  have mul_106 : (Inv_100.box (Inv_100.wei_100 G) (Inv_100.wei_100 H)).Y V =
      (Inv_100.wei_100 fun α => Inv_100.box (G α) (H α)).Y (fun o => prod_fun_equiv (V o)) := by
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [centered_coordinate_family_bound (W := fun α o => prod_fun_equiv (V o) α) h_integrable_60 h_loc_11380.1]
    · rfl
    · exact fun α => ⟨bou_100.mono ((G α).fix _ (h_loc_10422 α))
        (FiniteMeasureModels.observable_relation_comp_1 (fun o => prod_fun_equiv (V o) α) Prod.fst), (G α).mean _ (h_loc_10422 α)⟩
    · exact fun α => ⟨bou_100.mono ((H α).fix _ (h_loc_2770 α))
        (FiniteMeasureModels.observable_relation_comp_1 (fun o => prod_fun_equiv (V o) α) Prod.snd), (H α).mean _ (h_loc_2770 α)⟩
  have shifted_commutator_sandwich_eq_zero : (global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' (Inv_100.wei_100 F))))).Y V =
      (Inv_100.wei_100 fun α => extend_siegel_family_2 (q' := q' α) θ (F α)).Y (fun o => prod_fun_equiv (V o)) := by
    rw [show (Inv_100.wei_100 fun α => extend_siegel_family_2 (q' := q' α) θ (F α)) =
      Inv_100.wei_100 fun α => global_bound_of_projective_image θ (square_corner_bounds_map θ Prod.fst (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_siegel_family_1 (q' := q' α) θ (F α)))) from rfl,
      ← projective_image_product_apply θ _ _ h_loc_11380]
    show mat_100 w.A.toNormalizedMeasureAction θ _ = mat_100 w.A.toNormalizedMeasureAction θ _
    congr 1
    rw [weighted_product_map _ (fun α => Prod.fst) θ _ h_loc_11380 h_loc_5685]
    show (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' (Inv_100.wei_100 F))).Y V ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) = _
    congr 1
    rw [show (Inv_100.wei_100 fun α => exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_siegel_family_1 (q' := q' α) θ (F α))) =
      Inv_100.wei_100 fun α => global_bound_of_projective_image 2 (square_corner_bounds_map 2 Prod.snd (square_corner_bounds_map 2 Prod.fst (extend_siegel_family_1 (q' := q' α) θ (F α)))) from rfl,
      ← projective_image_product_apply 2 _ _ h_loc_11380]
    show mat_100 w.A.toNormalizedMeasureAction 2 _ = mat_100 w.A.toNormalizedMeasureAction 2 _
    congr 1
    rw [weighted_product_map _ (fun α => Prod.snd) 2 _ h_loc_11380 h_loc_15161, weighted_product_map _ (fun α => Prod.fst) 2 _ h_loc_11380 h_loc_5685,
      show (Inv_100.wei_100 fun α => extend_siegel_family_1 (q' := q' α) θ (F α)) = Inv_100.wei_100 fun α => square_corner_bounds_map θ Prod.snd
        (exi_108 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (padic_condition_add_val (q α) (q' α)) (F α)) from rfl,
      weighted_product_map _ (fun α => Prod.snd) θ _ h_loc_11380 h_loc_15161]
    rfl
  rw [shifted_commutator_sandwich_eq_zero, mul_106]
  exact hN _ h_loc_11380

end Split

end ExtendedRiemannHypothesis_1.ModularAverages
