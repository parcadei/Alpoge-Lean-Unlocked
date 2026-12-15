module
public import P.SubmoduleValueEqLimit_M62837
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.FiltrationRankBound_M60134

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace NumberFieldVolumes_2
open ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem weighted_derivative_sum (hk : 1 ≤ k) (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.WeightedSublatticeFiltration E s W) (n : ℤ) :
    Fin_101.eta_100 ((unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule
        (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * Fin_101.eta_100 (W (n - 3)) := by
  have exists_square_parameter_configuration : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [Fin_101.measure_sum_index_submodule, weighted_atlas_transform.rank_direct_sum_eq_sum]
  have h1 := GaloisConjugation.filtration_rank_bound E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), Fin_101.eta_100 ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), Fin_101.eta_100 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => Fin_101.ratio_multiplier_mono (exists_square_parameter_configuration p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), Fin_101.eta_100 (W (n - 3)) = (∑ v, s v : ℕ) * Fin_101.eta_100 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end NumberFieldVolumes_2
end com_125.Field
