module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
import P.ValuationMatrixEqOfSameFibers_M06836
import P.FilteredCardScaleBound_M36698
import P.DirectSumObservableComp_M06617
import P.LexProductLe_M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.CongruenceMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem invariant_translation_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : Inv_100 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => residue_translate Z (T γ)) (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (invariant_siegel_family ((r : ℝ≥0) + ρ₀) T) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have hR : ResidueMeasure_16.fiber_support_bound v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) aev_102.1) _, ModularSets.filtered_card_scale_bound aev_102 v T hT hnm,
      ModularSets.modular_family_log_bound aev_102 v T hq hΓ⟩
  have h_loc_9143 := ResidueMeasure_16.initial_coordinate_factorization (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => restrict_initial_coordinates v i) (fun _ _ => rfl) hR
  have h_loc_19040 := FiniteIndexData.le_of_square_corner_bounds h_loc_9143 (FiniteSpaceMass.square_corner_add_observable (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => residue_translate Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨residue_translate Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [residue_translate] using this
    · funext α
      simp [residue_translate]
  have h_loc_12400 := FiniteIndexData.invariant_product_action (h_loc_16278 := fun Z γ => residue_translate Z (T γ)) hbij (fun _ _ => rfl) h_loc_19040
  have hlo_101 := PeriodBounds.scale_product_error_le aev_102 hρ
  exact FiniteIndexData.family_le_mono h_loc_12400 (by simpa using hlo_101)

end ExtendedRiemannHypothesis_1.complex_period_condition.CongruenceMeasure_2
