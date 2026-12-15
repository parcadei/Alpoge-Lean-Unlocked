module
public import P.SubmoduleValueEqLimit_M62837
public import P.SymmetricPowerSubspaceMap_M18564
import P.OnePointFactorNeZero_M86677
import P.PolynomialExpressionBoundMapOfMonomial_M22454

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

theorem map_unimodular_succ (E : h.IntegralUnimodularLifts k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (eva_108 : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    int_102.Sub.exi_108 (weighted_atlas_transform.linear_form_mul_matrix α β e) (unimodular_coordinate_submodule E v a (e + 1)) = unimodular_coordinate_submodule E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have spe_100 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [spe_100]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm eva_108))
  show int_102.Sub.exi_108 _ (int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) (e + 1)) (scalar_orbit_submodule (E.z v) a (e + 1))) =
    int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (scalar_orbit_submodule (E.z v) a e)
  rw [symmetric_power_subspace_map hg, map_scalar_orbit_succ _ _ _ _ hb]

open Polynomial in
theorem map_unimodular_degree (E : h.IntegralUnimodularLifts k) (v : Fin k) (wed_100 : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : L[X]) m e) (unimodular_coordinate_submodule E v a e) = unimodular_coordinate_submodule E v a m := by
  induction i with
  | zero =>
    intro m e h_loc_1208
    subst h_loc_1208
    simp [weighted_atlas_transform.PolynomialMatrixAction.coefficient_matrix_one_diag]
  | succ i ih =>
    intro m e h_loc_1208
    subst h_loc_1208
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul (X ^ i) hp, ← int_102.Sub.matrix_pullback_comp,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : weighted_atlas_transform.rectangular_polynomial_matrix (X : L[X]) m (m + 1) = weighted_atlas_transform.linear_form_mul_matrix (1 : L) 0 m := by
      rw [weighted_atlas_transform.affine_matrix_eq_coeff_matrix]; simp
    rw [hl]
    exact map_unimodular_succ E v a m (by simpa using wed_100)

open Polynomial in
theorem drop_unimodular_tuple_subspace (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    drop_coordinates h i (unimodular_tuple_subspace E s n e) = unimodular_tuple_subspace E s n (e - i) := by
  have hc : (toF (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : L[X]) (e - i) e := by
    change (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [weighted_atlas_transform.map_polynomial_coefficient_matrix]
    simp
  unfold drop_coordinates unimodular_tuple_subspace
  rw [hc, Fin_101.comap_finite_infimum]
  refine iInf_congr fun v => ?_
  have wed_100 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using this
  exact map_unimodular_degree E v wed_100 _ i (e - i) e (Nat.sub_add_cancel hi)

end ArithmeticMeasures
end com_125.Field
