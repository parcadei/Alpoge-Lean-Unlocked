module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SubmoduleValueEqLimit_M62837
public import P.EventuallyCommonZeroCondition_M35098
public import P.DataReindexShift_M26028
public import P.LocalizedIndicatorWeightSubEq_M07097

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
namespace GaloisEmbeddings_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

def of_integral_unimodular_tuple (E : h.IntegralUnimodularLifts k) (R : Fin k → ℕ) (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v)) : weighted_atlas_transform.Data_1 h.W.M k where
  g := E.g
  det := E.det
  exists_uniform_weight_relation := E.exists_uniform_weight_relation
  z := E.z
  R := R
  int := hR

theorem fiber_invariant_at_infinity (E : h.IntegralUnimodularLifts k) (R : Fin k → ℕ) (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v))
    (h₀ : E.uniform_polynomial_criterion (0, 1)) : (of_integral_unimodular_tuple E R hR).exi_113 (0, 1) = E.exi_113 (0, 1) := by
  have h₀' : (of_integral_unimodular_tuple E R hR).uniform_polynomial_criterion (0, 1) := h₀
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀', ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀]
  have key := weighted_atlas_transform.data_reindex_shift E.toData_1 (of_integral_unimodular_tuple E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [of_integral_unimodular_tuple]⟩) (fun v => by simp [of_integral_unimodular_tuple])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem map_eq_unimodular_tuple_subspace (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (n * s v)) (e : ℕ) :
    (of_integral_unimodular_tuple E (fun v => n * s v) hR).map_111 e = unimodular_tuple_subspace E s n e := by
  simp only [weighted_atlas_transform.Data_1.map_111, unimodular_tuple_subspace, unimodular_coordinate_submodule, of_integral_unimodular_tuple]
  push_cast
  rfl

theorem binary_monomial_submodule_map (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (n * s v)) (j : ℕ) :
    (E.exi_113 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (j + 1)) (unimodular_tuple_subspace E s n (j + 1)) := by
  have h₀' : (of_integral_unimodular_tuple E (fun v => n * s v) hR).uniform_polynomial_criterion (0, 1) := h₀
  have key := PrimeMatrixMethods.filtration_map_binary_row (of_integral_unimodular_tuple E (fun v => n * s v) hR) h₀' j
  rw [fiber_invariant_at_infinity E _ hR h₀, map_eq_unimodular_tuple_subspace] at key
  have h_loc_4634 : ((of_integral_unimodular_tuple E (fun v => n * s v) hR).arithmetic_compatibility_of_three_comparisons : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, of_integral_unimodular_tuple, Finset.mul_sum]
  rw [h_loc_4634] at key
  exact key

end GaloisEmbeddings_1
end ArithmeticMeasures
end com_125.Field
