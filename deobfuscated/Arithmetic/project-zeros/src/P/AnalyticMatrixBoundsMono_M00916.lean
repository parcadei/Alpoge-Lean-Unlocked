module

public import P.SquareCornerBounds_M08298
import P.BoundedParameterOfRelation_M09987
import P.LocalizedIndicatorWeightSubEq_M07097
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.ResidueWeightEqSucc_M71103
import P.ExistsGroupFactorization_M78171
import P.ExistsMaximalIdealOfValuation_M89781
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.PrimePowerLiftConditionReindex_M74183
import P.ScaledEntropyErrorLeInvPow_M44968
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797
import P.BoundedMultiplierOfCellBounds_M26407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem lex_product_nonneg (τ h : ℝ) : 0 ≤ int_to_lex_product τ h := Real.sqrt_nonneg _

private theorem lex_product_mono_1 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : int_to_lex_product τ h ≤ int_to_lex_product τ h' := by
  unfold int_to_lex_product
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem analytic_matrix_bounds_mono {y : Inv_100 w Γ} {S Λ Λ' e e' : ℝ} (h : dist_le_of_observable_family_close y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    dist_le_of_observable_family_close y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := lex_product_nonneg τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem analytic_matrix_bounds_map_1 {f : Γ' → Γ} (hf : padic_coefficient_condition f) {y : Inv_100 w Γ} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e) :
    dist_le_of_observable_family_close (exi_108 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (uniformization_comp_1 hf X hX) (uniformization_comp_1 hf X' hX') τ h0 h1 ?_
  refine le_trans (ResidueSums.event_functional_mono fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem analytic_bounds_add {y y' : Inv_100 w Γ} {S Λ Λ' e e' : ℝ} (h : dist_le_of_observable_family_close y S Λ e) (h' : dist_le_of_observable_family_close y' S Λ' e') :
    dist_le_of_observable_family_close (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  linarith

theorem analytic_matrix_bounds_smul_1 (c : ℝ≥0) {y : Inv_100 w Γ} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e) :
    dist_le_of_observable_family_close (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [MetricCone.dist_smul_smul]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem analytic_matrix_bounds_corner (ρ : ℝ≥0) (φ : Γ → Θ) {y : Inv_100 w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : dist_le_of_observable_family_close y S Λ e) : dist_le_of_observable_family_close (square_corner_bounds_map ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X' o)) ≤ _
  have hp : (thi_100 fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (ResidueSums.event_functional_mono fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : characteristic_locus → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X' o)) ≤
      2 * int_to_lex_product τ (Real.log (Fintype.card Θ)) := normalized_action_comparison w.A.toNormalizedMeasureAction (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := lex_product_mono_1 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem analytic_bounds_projection (θ : ℝ≥0) {y : Inv_100 w Γ} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e) : dist_le_of_observable_family_close (global_bound_of_projective_image θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (dist_local_mean_le ((y.fix X hX).parameter_condition_of_local hX.1) ((y.fix X' hX').parameter_condition_of_local hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem bounded_parameter_swap {Γ₁ Γ₂ : Type} {Z₁ : characteristic_locus → Γ₁} {Z₂ : characteristic_locus → Γ₂} {u : w.A.M.F}
    (h : bou_100 (exi_114 Z₁ Z₂) u) : bou_100 (exi_114 Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [exi_114, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem analytic_matrix_bounds_push [Nonempty Φ] {y : Inv_100 w (Γ × Φ)} {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e) : dist_le_of_observable_family_close (push y) S Λ e := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  obtain ⟨U, hU, hind⟩ := exists_independent_subset_rank_bound Φ (hX.1.exi_114 hX'.1)
  have hiX : Indep X U := (hind.mono (FiniteMeasureModels.random_variable_relation_refl U) (FiniteMeasureModels.observable_relation_prime_power_zero_one X X')).symm
  have h_loc_22603 : Indep X' U := (hind.mono (FiniteMeasureModels.random_variable_relation_refl U) (FiniteMeasureModels.coordinate_pair_relation X X')).symm
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hiX⟩
  have h_loc_3741 : siegel_uniformization_1 (exi_114 X' U) := uniform_pair_iff.2 ⟨hX', hU, h_loc_22603⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * int_to_lex_product τ S
  rw [push_family_apply_1 y X U h_le_5808, push_family_apply_1 y X' U h_loc_3741]
  have hf : bou_100 (exi_114 U X) (y.Y (exi_114 X U)) := bounded_parameter_swap (y.fix _ h_le_5808)
  have hf' : bou_100 (exi_114 U X') (y.Y (exi_114 X' U)) := bounded_parameter_swap (y.fix _ h_loc_3741)
  rw [← ModularMeasures.bounded_filtration_map_eq (W := w.A.toNormalizedMeasureAction) hind (FiniteMeasureModels.observable_relation_prime_power_zero_one X X') hf,
    ← ModularMeasures.bounded_filtration_map_eq (W := w.A.toNormalizedMeasureAction) hind (FiniteMeasureModels.coordinate_pair_relation X X') hf']
  refine (ModularMeasures.dist_filtration_map_le_1 _ _ _).trans (h _ _ h_le_5808 h_loc_3741 τ h_le_4907 hτ1 ?_)
  refine le_trans (ResidueSums.event_functional_mono fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [exi_114, hx]

private theorem filtration_dist_le {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have r1 : dist ((t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u')) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • u').prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [Ari_102.MetricCone.dist_smul_smul] at c
  have h4 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u)) ((t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ((t • u').prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u'))
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • u)) ((t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))]

theorem analytic_bounds_family {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → Inv_100 w Γ} {S Λ e : ℝ} (h : ∀ v, dist_le_of_observable_family_close (z v) S Λ e) :
    dist_le_of_observable_family_close (has_100 hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * int_to_lex_product τ S with hE
  have hip : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := filtration_dist_le (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ h_le_4907 hτ1 hpr) t.2
    linarith
  have hlo_133 := Ari_102.weighted_atlas_transform.dist_eval_le_sum_dist (wei_102 hν t R z X) (wei_102 hν t R z X') rfl _ tan_101
  have hsum : ∑ v, dist ((wei_102 hν t R z X).z v) ((wei_102 hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (siegel_family_value hν pt t R z X) (siegel_family_value hν pt t R z X') ≤ e + 2 / t + Λ * int_to_lex_product τ S
  unfold siegel_family_value
  rw [Ari_102.MetricCone.dist_smul_smul]
  have hc := Mri_100.dist_normalize_le_of_zero hm ((wei_102 hν t R z X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((wei_102 hν t R z X').exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have prime_condition_of_integral_matrix : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((wei_102 hν t R z X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation
        ((wei_102 hν t R z X').exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (hlo_133.trans hsum)) prime_condition_of_integral_matrix
    _ = e + 2 / t + Λ * int_to_lex_product τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section arithmetic_scheme_data

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem analytic_bounds_of_lift (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : dist_le_of_observable_family_close (exists_algebraically_closed_lift ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) (hX.1.exi_114 hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : characteristic_locus → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : siegel_uniformization_1 B ∧ Indep B (exi_114 X X') :=
    Indep.finite_polynomial_system_estimate hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : characteristic_locus → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : siegel_uniformization_1 A₂ ∧ Indep A₂ (exi_114 X X') :=
    Indep.finite_polynomial_system_estimate hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A₁) :=
    uniform_pair_iff.2 ⟨hX, hA, (hind.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one X X')).symm⟩
  have h_loc_2976 : siegel_uniformization_1 (exi_114 X' A₂) :=
    uniform_pair_iff.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation X X')).symm⟩
  show dist ((push (product_siegel_family_1 ρ q' y)).Y X) ((push (product_siegel_family_1 ρ q' y)).Y X') ≤ 0 + 2 * ρ * int_to_lex_product τ S
  rw [push_family_apply_1 _ X A₁ h_loc_12507, push_family_apply_1 _ X' A₂ h_loc_2976]
  have hf := bounded_parameter_swap ((product_siegel_family_1 ρ q' y).fix _ h_loc_12507)
  have hf' := bounded_parameter_swap ((product_siegel_family_1 ρ q' y).fix _ h_loc_2976)
  rw [← ModularMeasures.bounded_filtration_map_eq (W := w.A.toNormalizedMeasureAction) hind (FiniteMeasureModels.observable_relation_prime_power_zero_one X X') hf,
    ← ModularMeasures.bounded_filtration_map_eq (W := w.A.toNormalizedMeasureAction) hA₂.2 (FiniteMeasureModels.coordinate_pair_relation X X') hf']
  refine (ModularMeasures.dist_filtration_map_le_1 _ _ _).trans ?_
  have h_loc_19086 : (fun o => combine_residue_families_1 (A₂ o) (X' o)) = fun o => combine_residue_families_1 (A₁ o) (X o) := by
    funext o α
    simp only [combine_residue_families_1, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => combine_residue_families_1 (A₁ o) (X o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A₁ o)
      (y.Y (fun o => combine_residue_families_1 (A₂ o) (X' o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A₂ o) ≤ _
  rw [h_loc_19086]
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, zero_add, MetricCone.dist_smul_smul]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : characteristic_locus → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have h_loc_24612 : (thi_100 fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (ResidueSums.event_functional_mono fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := com_125.normalized_action_comparison w.A.toNormalizedMeasureAction hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) h_le_4907 hτ1 h_loc_24612
  rw [hcard] at hF
  have hk := lex_product_mono_1 (h := Real.log (∏ α, (q α : ℝ))) h_le_4907 hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A₁ o) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A₂ o)
      ≤ ρ * (2 * int_to_lex_product τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * int_to_lex_product τ S) := by gcongr
    _ = 0 + 2 * ρ * int_to_lex_product τ S := by ring

theorem residue_product_estimate (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => combine_residue_families_1 a d) (exists_algebraically_closed_lift ρ q' y)
      (Inv_100.wei_100 fun α => (Inv_100.differential_height_data_of_coordinates_2 ρ : Inv_100 w (ZMod (q'' α))))
      (2 * ρ * int_to_lex_product (∑ α, (q'' α : ℝ) / q' α) S) :=
  ModularLogBounds.residue_lift_comparison_1 ρ y hS

end arithmetic_scheme_data

end FiniteIndexData

end ExtendedRiemannHypothesis_1
