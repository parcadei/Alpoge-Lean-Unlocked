module
public import P.MemReindexIff_M52419
public import P.DropUnimodularTupleSubspace_M13152
public import P.UnimodularTupleDegreeBound_M34194
public import P.TupleSubspaceGenerated_M54655

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem degree_tuple_subspace_bound {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.GeneratedSublattice G →
      h.finite_model_statistic G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.finite_model_statistic (submodule_value_eq_limit h i G) + h.finite_model_statistic (drop_coordinates h q G))
    (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.WeightedSublatticeFiltration E s W)
    {N : ℕ} (hN : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (N * s v)) (t : ℕ) :
    h.finite_model_statistic (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.finite_model_statistic ((E.exi_113 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.finite_model_statistic (unimodular_tuple_subspace E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (tuple_subspace_generated E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := drop_unimodular_tuple_subspace E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have exists_weighted_homogeneous_monic_relation : h.finite_model_statistic (drop_coordinates h sg (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.finite_model_statistic (unimodular_tuple_subspace E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.finite_model_statistic (submodule_value_eq_limit h i (unimodular_tuple_subspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.finite_model_statistic ((E.exi_113 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := drop_unimodular_tuple_subspace E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have exi_115 := unimodular_tuple_degree_bound E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [submodule_value_eq_limit, hte, matrix_eq_binary_monomial_row_1, exi_115]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [exists_weighted_homogeneous_monic_relation, Finset.sum_congr rfl hgr] at key
  exact key

end ArithmeticMeasures
end com_125.Field
