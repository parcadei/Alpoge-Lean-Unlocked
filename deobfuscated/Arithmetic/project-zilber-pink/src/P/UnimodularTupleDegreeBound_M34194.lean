module
public import P.SubmoduleValueEqLimit_M62837
public import P.FiberInvariantAtInfinity_M92136
public import P.MapRationalBinaryMonomialRow_M65149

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

theorem unimodular_tuple_degree_bound (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.WeightedSublatticeFiltration E s W) {N : ℕ} (hN : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) e) (unimodular_tuple_subspace E s ((N : ℤ) - t) e) =
        (E.exi_113 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (GaloisEmbeddings_1.binary_monomial_submodule_map E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have wed_100 := AdelicMeasure_9.map_rational_binary_monomial_row E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at wed_100
    rw [← wed_100, ih (by omega)]
    congr 1
    push_cast
    ring

end ArithmeticMeasures
end com_125.Field
