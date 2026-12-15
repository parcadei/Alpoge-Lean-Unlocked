module
public import P.SubmoduleValueEqLimit_M62837
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.PowUnit_M60539
public import P.BasePowMono_M19577
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.ExistsMarkedCurveFamily_M13905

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

theorem symmetric_power_matrix_mul_inv (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    weighted_atlas_transform.symmetric_power_matrix g e * weighted_atlas_transform.symmetric_power_matrix g⁻¹ e = 1 := by
  rw [← weighted_atlas_transform.symmetric_power_matrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), weighted_atlas_transform.symmetric_power_matrix_one]

theorem unimodular_lift_det_ne_zero (E : h.IntegralUnimodularLifts k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem pow_le_unimodular_coordinate (E : h.IntegralUnimodularLifts k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : int_102.Sub.pow (Fin e) U ≤ unimodular_coordinate_submodule E v a e := by
  rw [← int_102.Sub.map_id_pow (symmetric_power_matrix_mul_inv (E.g v) (unimodular_lift_det_ne_zero E v) e) U]
  refine int_102.Sub.map_monomial_1 _ ?_
  rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
  exact weighted_atlas_transform.submodule_family_sum_mono hU

theorem weighted_filtration_sum_inclusion (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.WeightedSublatticeFiltration E s W) (n : ℤ) :
    int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule
        (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [int_102.Sub.pow_sum_index]
  refine int_102.Sub.sum_index_submodule_mono (le_iInf fun v => pow_le_unimodular_coordinate E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
    refine weighted_atlas_transform.submodule_family_sum_mono fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end NumberFieldVolumes_2
end com_125.Field
