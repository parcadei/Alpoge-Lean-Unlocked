module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.ValuationMatrixEqOfSameFibers_M06836
public import P.FilteredCardScaleBound_M36698
public import P.LexProductLe_M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem integer_matrix_scale_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : Inv_100 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => residue_translate Z (T γ)) (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (invariant_fiber_family r v ρ₀ T) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have hR : ResidueMeasure_16.fiber_support_bound v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) aev_102.1) _, ModularSets.filtered_card_scale_bound aev_102 v T hT hnm,
      ModularSets.modular_family_log_bound aev_102 v T hq hΓ⟩
  have h1 := ResidueMeasure_16.initial_coordinate_factorization (w := w) (q' := q') v ρ₀ Y T (fun i => restrict_initial_coordinates v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : SquareCornerBounds (add (SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card (fun i => SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_family 1 fun γ => restrict_initial_coordinates v i (T γ)) r)
      (SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_family ρ₀ T)) (invariant_fiber_family (w := w) r v ρ₀ T) 0 := by
    have := ResidueMeasure_16.valuation_sub_mul_lt_of_close
      (SquareCornerBounds.add (ResidueMeasure_16.square_corner_bounds_symm_1 (SignedPairingIdentities.FiniteMeasureSum_6.square_corner_bounds_of_fiber r v T))
        (ResidueMeasure_16.zero_corner_bounds_of_eq (y := SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_family ρ₀ T) fun _ _ => rfl))
      (ResidueMeasure_16.zero_corner_bounds_of_eq (y' := invariant_fiber_family (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, Inv_100.combine_siegel_families, SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_identity]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => residue_translate Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [residue_translate] using this
  have h3 := invariant_product_action (h_loc_16278 := fun Z γ => residue_translate Z (T γ)) h0 (fun _ _ => rfl) (le_of_square_corner_bounds h1 hN)
  refine family_le_mono h3 ?_
  have := PeriodBounds.scale_product_error_le aev_102 hρ
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularIntegral
