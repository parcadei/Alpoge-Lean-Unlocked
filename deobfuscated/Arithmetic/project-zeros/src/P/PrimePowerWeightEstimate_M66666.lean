module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.LocalExponentSumSubCorrection_M52190
public import P.PadicCoefficientModulus_M27677
public import P.ExistsNonnegativeFamilyPair_M21336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem prime_power_weight_estimate : ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, com_125.nonnegative_function_family_bound sc.n (p α) ∧ com_125.nonnegative_function_family_bound sc.n (g α) ∧ com_125.nonnegative_function_family_bound sc.n (g' α) ∧ com_125.nonnegative_function_family_bound sc.n (top α)) →
    (∀ α, transfer_invariant_valuation_predicate.is_ball_bound (p α) ∧ transfer_invariant_valuation_predicate.is_ball_bound (g α) ∧ transfer_invariant_valuation_predicate.is_ball_bound (g' α) ∧ transfer_invariant_valuation_predicate.is_ball_bound (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound sc.n a → transfer_invariant_valuation_predicate.is_ball_bound a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q a)) ∧
      (∃ ζ : ResidueCellEstimate w sc (q α) a, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc (q' α) a, prime_power_residue_family_condition.ResidueMomentBounds ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, ResidueCellEstimate w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, ResidueCellEstimate w sc (q' α) (g α))
      (ζ : ∀ α, ResidueCellEstimate w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) → (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₂ α)) → (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.push (residue_product_family lam (1 - lam) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100) (Inv_100.wei_100 fun α => (ζ₂ α).toInv_100)))
      (Inv_100.wei_100 fun α => (ζ α).toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * √(Fintype.card σ)) := by
  intro w sc transfer_invariant_valuation_predicate σ _ _ q q' _ _ p g g' top lam homogeneous_pred hT h_loc_2028 _ hst h_loc_18428 hg hg' h_loc_16183 hgg' hp h_loc_17156 htop hsup
    hlo_172 h_loc_17165 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_loc_3471 := ModularMeasure_6.uniform_lift_dist_bound (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toInv_100)
    (G := fun α => (ζ₂ α).toInv_100) (H := fun α => (ζ α).toInv_100) (e := fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 5) (fun _ => hlo_101)
    (fun α _ _ h_loc_11117 => ModularMeasure_6.exists_nonnegative_family_pair homogeneous_pred hT h_loc_2028 (hst α) (h_loc_18428 α) (hg α) (hg' α) (h_loc_16183 α)
      (hgg' α) (hp α) (h_loc_17156 α) (htop α) (hsup α) (hlo_172 α) (h_loc_17165 α) (hζ₁ α) (hζ₂ α) (hζ α) h_loc_11117)
  intro X hX
  refine (h_loc_3471 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hlo_101]
  ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
