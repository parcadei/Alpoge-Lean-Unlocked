module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.BasisCardPos_M08997
public import P.SublatticeWeightTop_M83406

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

def unimodular_coordinate_submodule (E : h.IntegralUnimodularLifts k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def unimodular_tuple_subspace (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, unimodular_coordinate_submodule E v (n * s v) e

open Polynomial in
def drop_coordinates (h : MaskedCoefficientBounds L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  int_102.Sub.exi_108 (toF (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def submodule_value_eq_limit (h : MaskedCoefficientBounds L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  int_102.Sub.map (toF (weighted_atlas_transform.exists_geometric_bound_of_generators (𝓞 L) (r - i) 0)) (drop_coordinates h i G)

theorem matrix_eq_binary_monomial_row_1 (e : ℕ) :
    (toF (weighted_atlas_transform.exists_geometric_bound_of_generators (𝓞 L) e 0) : Matrix Unit (Fin e) L) = weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, weighted_atlas_transform.exists_geometric_bound_of_generators, weighted_atlas_transform.binary_monomial_row, hj]
  · simp [toF, weighted_atlas_transform.exists_geometric_bound_of_generators, weighted_atlas_transform.binary_monomial_row, hj, zero_pow hj]

end ArithmeticMeasures
end com_125.Field
