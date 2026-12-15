import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsBoundedLocalIdealExpansion_M91288
import P.CurvePointBound_M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.C.WeierstrassPolynomials

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.V.WeierstrassPolynomials_3

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

theorem weierstrass_derivation_substitution (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    V.recursive_weight_bound l C = l * ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (l / definable_exists_of_reindexing T ^ 2) := by
  rw [V.recursive_weight_bound, finprod_mem_eq_finite_toFinset_prod _ (finite_of_finite_affine_subgroup l C)]

theorem affine_subgroup_product_formula (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    polynomial_ideal_point_set_condition l C = ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (X - Polynomial.C (definable_exists_of_reindexing T)) := by
  rw [polynomial_ideal_point_set_condition, finprod_mem_eq_finite_toFinset_prod _ (finite_of_finite_affine_subgroup l C)]

theorem coeff_zero_eq_prod_neg (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    (polynomial_ideal_point_set_condition l C).coeff 0 = ∏ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, (-definable_exists_of_reindexing T) := by
  rw [coeff_zero_eq_eval_zero, affine_subgroup_product_formula, eval_prod]
  simp

theorem elliptic_constant_coeff_identity (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] :
    V.recursive_weight_bound l C = l * (l ^ (finite_of_finite_affine_subgroup l C).toFinset.card / ((polynomial_ideal_point_set_condition l C).coeff 0) ^ 2) := by
  rw [weierstrass_derivation_substitution, coeff_zero_eq_prod_neg, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq characteristic_locus] in
theorem valuation_prod_eq_sum {ι : Type} (w : AddValuation characteristic_locus (WithTop ℤ)) (s : Finset ι) (g : ι → characteristic_locus) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end residue_matrix_condition_6.C.WeierstrassPolynomials

namespace residue_matrix_condition_6.C

open Polynomial residue_matrix_condition_6.V.WeierstrassPolynomials_3 residue_matrix_condition_6.C.WeierstrassPolynomials

theorem weierstrass_valuation_condition_holds_1 : subgroup_invariant_mem_of_coeff_mem := by
  intro characteristic_locus _ _ _ l _ _ C _ _ K0 hl co_mul_vec_eq_map_of_real_mul_vec
  rw [elliptic_constant_coeff_identity]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (co_mul_vec_eq_map_of_real_mul_vec 0) _))

theorem valued_field_criterion_2 : subgroup_invariant_valuation_formula := by
  intro characteristic_locus _ _ _ w l _ _ C _ hx
  rw [weierstrass_derivation_substitution, valuation_exponent_eq_of_agree, AddValuation.map_mul, valuation_prod_eq_sum]
  have key : ∀ T ∈ (finite_of_finite_affine_subgroup l C).toFinset, w (l / definable_exists_of_reindexing T ^ 2) = w l := by
    intro T hT
    have h0 : w (definable_exists_of_reindexing T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end residue_matrix_condition_6.C
