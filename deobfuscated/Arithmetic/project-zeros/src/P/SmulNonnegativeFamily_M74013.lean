module
public import P.ResidueDerivationData_M23050

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem smul_nonnegative_family {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem smul_ball_bound {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) :
    transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem exists_residue_moment (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam) :
    (∃ ζ : ResidueCellEstimate w sc q p, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q ((1 - lam) • g'), prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧
      (∃ ζ : ResidueCellEstimate w sc q' ((1 - lam) • g), prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q' ((1 - lam) • g'), prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧
      (∃ ζ : ResidueCellEstimate w sc q ((1 - lam) • g), prime_power_residue_family_condition.ResidueMomentBounds ζ) := by
  obtain ⟨sp, sg, h_loc_10991, -⟩ := H.concatenate_intervals
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) (by positivity)
  have GermExpressionBound := H.exists_uniform_prime_thresholds p sp sum_vanishes_iff_on_uniqueness_sets hp
  have h_loc_24759 := H.exists_uniform_prime_thresholds _ (smul_nonnegative_family h_loc_10991 (1 - lam)) (smul_ball_bound tg' (1 - lam)) hg'
  have Adj_101 := H.exists_uniform_prime_thresholds _ (smul_nonnegative_family sg (1 - lam)) (smul_ball_bound tg (1 - lam)) hg
  exact ⟨GermExpressionBound.2.1, h_loc_24759.2.1, Adj_101.2.2, h_loc_24759.2.2, Adj_101.2.1⟩

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
