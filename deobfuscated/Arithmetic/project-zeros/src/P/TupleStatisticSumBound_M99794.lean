module

public import P.TupleSubspaceGenerated_M49697
public import P.SublatticeInjectiveMatrixBound_M48806
public import P.OneLeHeight_M24662

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem tuple_statistic_sum_bound (d : SubspaceDegree A) (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) (n : ℤ) :
    d.deg (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) -
        36 * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (unimodular_tuple_subspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
  have h := CoordinateFrameHypotheses.tuple_degree_sum_bound d hk E h₀ hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by ring] at h
  have hsum : ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) =
      ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  rw [hsum] at h
  exact h

end com_125
