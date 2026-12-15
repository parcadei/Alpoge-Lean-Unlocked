module

public import P.ComapUnimodularSubmoduleSucc_M62390
public import P.SubmoduleValueEqLimit_M04575
import P.OnePointFactorNeZero_M86677
import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

open Polynomial in
theorem map_unimodular_coordinate_submodule {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (wed_100 : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : ℚ[X]) m e) (unimodular_coordinate_submodule E v a e) = unimodular_coordinate_submodule E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [weighted_atlas_transform.PolynomialMatrixAction.coefficient_matrix_one_diag]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul (X ^ i) hp, ← int_102.Sub.matrix_pullback_comp,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : weighted_atlas_transform.rectangular_polynomial_matrix (X : ℚ[X]) m (m + 1) = weighted_atlas_transform.linear_form_mul_matrix (1 : ℚ) 0 m := by
      rw [weighted_atlas_transform.affine_matrix_eq_coeff_matrix]; simp
    rw [hl]
    exact map_coordinate_submodule_succ E v a m (by simpa using wed_100)

open Polynomial in
theorem drop_unimodular_tuple_subspace {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : drop_coordinates i (unimodular_tuple_subspace E s n e) = unimodular_tuple_subspace E s n (e - i) := by
  have hc : cast_int_matrix ℚ (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : ℤ[X]) (e - i) e) = weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : ℚ[X]) (e - i) e := by
    change (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [weighted_atlas_transform.map_polynomial_coefficient_matrix]
    simp
  unfold drop_coordinates unimodular_tuple_subspace
  rw [hc, Fin_101.comap_finite_infimum]
  refine iInf_congr fun v => ?_
  have wed_100 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using this
  exact map_unimodular_coordinate_submodule E v wed_100 _ i (e - i) e (Nat.sub_add_cancel hi)

end com_125
