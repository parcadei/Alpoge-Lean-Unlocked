import P.MulMemMulWeightFiltration_M42694
import P.WittCoefficientConditionOfVariables_M85252

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (relation_term_weight_2)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

open finite_place_sum_bounds in
theorem finite_place_sum_estimates : finite_place_sum_bounds := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1)))),
      weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_le_7064
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N h_le_7064)
  rw [← hsum, weighted_moment_condition, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => witt_specialization_bound hr f hk _ N (NaturalScalarFamilyCondition.polynomial_vanishing_condition_holds_1 _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end w_arith.Flat.One
