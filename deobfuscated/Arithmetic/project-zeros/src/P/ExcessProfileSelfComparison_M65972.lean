module
public import P.NegMulErrorBound_M48366
public import P.ProfileComparisonComm_M69737

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem excess_profile_self_comparison {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) (θ : ℝ≥0) :
    weight_pair_discrepancy sc.n a (fun m μ => min (a m μ) θ) =
      profile_comparison sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.concatenate_intervals.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold weight_pair_discrepancy profile_comparison
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_loc_4310 := IntegralEstimates.integrable_supported_profile hm hm h1 h1 hs m
  have h_loc_11020 := IntegralEstimates.integrable_supported_profile hmb hmb hb1 hb1 hbs m
  have h_loc_21929 := IntegralEstimates.integrable_supported_profile hm hmb h1 hb1 hs m
  have ite_101 : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := h_loc_4310.add h_loc_11020
  have ite_102 : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := h_loc_21929.const_mul 2
  rw [← integral_add h_loc_4310 h_loc_11020, ← integral_const_mul, ← integral_sub ite_101 ite_102]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration
