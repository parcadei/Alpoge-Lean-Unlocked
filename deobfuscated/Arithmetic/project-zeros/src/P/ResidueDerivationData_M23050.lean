module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.LocalExponentSumSubCorrection_M52190
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure ResidueDerivationData (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  bounded_basis_of_large_gap : lam ≤ 1
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc
  log_terms_le_fractional_powers : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  concatenate_intervals : com_125.nonnegative_function_family_bound sc.n p ∧ com_125.nonnegative_function_family_bound sc.n g ∧ com_125.nonnegative_function_family_bound sc.n g' ∧ com_125.nonnegative_function_family_bound sc.n top
  tiles : transfer_invariant_valuation_predicate.is_ball_bound p ∧ transfer_invariant_valuation_predicate.is_ball_bound g ∧ transfer_invariant_valuation_predicate.is_ball_bound g' ∧ transfer_invariant_valuation_predicate.is_ball_bound top
  ad_mul_vec_mem : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  zero_or_one : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  top_eq_zero_or_one : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  standard_growth_le : ∀ j μ, g j μ ≤ g' j μ
  residue_inf_pp_le_of_valuation_le : ∀ j μ, p j μ ≤ lam
  inf_eq_map_ad_range : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  exists_uniform_prime_thresholds : ∀ (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound sc.n a → transfer_invariant_valuation_predicate.is_ball_bound a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q a)) ∧
      (∃ ζ : ResidueCellEstimate w sc q a, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q' a, prime_power_residue_family_condition.ResidueMomentBounds ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  augmented_variable : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
