import Mathlib
import P.CubicSplittingHeightData_M33870
import P.SummableAbsNormNegRpow_M23285

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K : Type*} [Field K] [NumberField K]

theorem prime_ideal_zeta_sum_mono {S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s := by
  have hf := Deduction_1.two_operator_vanishing_principle.valuation_matches_extension.summable_abs_norm_neg_rpow K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator S) (hf.indicator T)
  exact Set.indicator_le_indicator_of_subset h h0 v

theorem prime_ideal_zeta_sum_union_le (S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  have hf := Deduction_1.two_operator_vanishing_principle.valuation_matches_extension.summable_abs_norm_neg_rpow K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype (S ∪ T) (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    ← Summable.tsum_add (hf.indicator S) (hf.indicator T)]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator (S ∪ T))
    ((hf.indicator S).add (hf.indicator T))
  have wed_100 := h0 v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [Set.indicator_apply, hS, hT, wed_100]

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
