module

public import P.IntervalIndexUnique_M63071
public import P.PowLeRpowInvOfMulLe_M05345

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem finite_ball_condition_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + linear_approximation_filter ≤ g.K) (h_le_313 : finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q) (hsq : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound sc.n a → g.is_ball_bound a →
      (∀ j μ, a j μ ≤ ball_row_profile g i₀ kl linear_approximation_filter m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q'' a)) ∧
      (∃ ζ : ResidueCellEstimate w sc Q a, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q' a, prime_power_residue_family_condition.ResidueMomentBounds ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : ball_row_profile g i₀ kl linear_approximation_filter m row j μ = 0 := by
      unfold ball_row_profile
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : com_125.nonnegative_function_family_bound m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have hei_103 := (ball_row_profile_dichotomy (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases hei_103 j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i := by
    intro j μ eva_108
    have hs : ball_row_profile g i₀ kl linear_approximation_filter m row j μ ≠ 0 := by
      intro h0
      exact eva_108 (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold ball_row_profile at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨h_cont_47, hQ⟩ := h_le_313 a hst hon h1 hsupp
  exact ⟨h_cont_47, hQ, (hsq a hst hon h1 hsupp).2⟩

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum
