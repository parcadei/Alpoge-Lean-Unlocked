module
public import P.FiniteMeasureScaleBounds_M03453
public import P.FiniteSetLogConditionHolds_M49606
public import P.ScaledFiltrationInvariantFamily_M72666
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_measure_condition_31 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q Q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → h * sc.T ^ 2 * Q₂ ≤ Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_arg_10194 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      (∀ J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η),
        Le combine_residue_families_1 (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)
          ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))) ∧
      Le combine_residue_families_1 (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ∧
      Le (fun a d => combine_residue_families_1 a (-d)) (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
        (Inv_100.differential_height_data_of_coordinates_2 1 : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂)) (C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

theorem finite_log_scale_estimate : finite_measure_condition_31 := by
  obtain ⟨c₁, C₁, h₁⟩ := ResidueSetDensity.finite_set_log_condition_holds
  obtain ⟨c₂, C₂, h₂⟩ := ResidueSetDensity.family_comparison_condition_holds
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q Q₂ _ _ _ R₀ hN hR h_le_4957 hQ h_loc_492 h_loc_19705 hL2 bounded_integral_weighted_coeff h_arg_11600 h_arg_811 hY hR₁ hR₂ J
  have ho := h₁ hN (FiniteMeasureScaleBounds.mono (le_max_left _ _) hR) h_le_4957 hQ h_loc_492 h_loc_19705 hL2 bounded_integral_weighted_coeff h_arg_11600 h_arg_811 hY hR₁ hR₂ J
  have hp := h₂ hN (FiniteMeasureScaleBounds.mono (le_max_right _ _) hR) h_le_4957 hQ h_loc_492 h_loc_19705 hL2 bounded_integral_weighted_coeff h_arg_11600 h_arg_811 hR₁ hR₂ J
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have h_le_210 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
  have hη : 0 ≤ η := hN.inv_sq_pos.le
  have hM := Real.sqrt_nonneg (Fintype.card (AdmissibleScale Φ β r) : ℝ)
  have h_loc_3961 := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have analytic_geometry : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have integral_finset : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have finite_group_eq : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_loc_5678 : C₂ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤
      max (max C₁ C₂) 0 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul finite_group_eq h_le_210 he analytic_geometry) hM
  refine ⟨fun J₂ => family_le_mono (ho J₂) ?_, family_le_mono hp.1 h_loc_5678, family_le_mono hp.2 h_loc_5678⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right integral_finset (he.trans h_le_210))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right integral_finset hη) h_loc_3961)) hM

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
