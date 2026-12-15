module
public import P.PrimeRingProperty_M96204
public import P.RealLogarithmEstimate_M11897
public import P.PowMemLevel_M80757
public import P.DedekindIdealBound_M81072
public import P.PowCoeffZero_M69958
public import P.FinitePolynomialAbsoluteValueBound_M22919
public import P.PolynomialListAbsoluteValue_M80699
public import P.NumberFieldLogBound_M19222
public import P.MapCompareLocalSections_M98182
public import P.MemFilteredPolynomialSubmoduleIff_M04998
public import P.FiniteSubmoduleFamily_M43589
public import P.MapCompareLocalSections_M04263
public import P.PolynomialRingAbsoluteValueBound_M38018
public import P.PowMemFiltered_M77052
public import P.MemCrossRatioFinset_M85222
public import P.MemFilteredPolynomialSubmoduleIff_M45336
public import P.ExistsPairRealizingDiameter_M07901
public import P.LinearMemFilteredPolynomial_M76564
public import P.PolynomialListAbsoluteValueBound_M55540
public import P.FieldPolynomialAbsoluteValue_M97236
public import P.HeightOneFinsetProperty_M74136
public import P.AevalWeightedSmul_M81074
public import P.FieldAlgebraProperty_M51039
public import P.WittSubCoeffZero_M34714

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

theorem finite_prefix_permutation_of_conjugate : prime_mul_compare_local_sections := prime_ring_property_1

theorem polynomial_atlas : polynomial_atlas_index_condition := number_field_absolute_value_bound_34 finite_prefix_permutation_of_conjugate

theorem prime_ring_criterion : witt_add_mul_linear_coeff_formulas := absolute_value_polynomial_estimate_1 finite_prefix_permutation_of_conjugate

theorem prime_field_property_8 : witt_coordinate_polynomial_comp_formula := polynomial_ring_absolute_value_bound polynomial_atlas prime_ring_criterion

theorem prime_field_polynomial_family : witt_coordinate_of_power_relation := prime_absolute_value_condition_9 prime_ring_criterion

theorem finite_ring_family_bound : arithmetic_abs_condition_1 := finite_ring_submodule_property

theorem polynomial_algebra_criterion : uniform_absolute_value_bound_2 := filtered_polynomial_algebra_condition

theorem integer_ring_criterion : filtered_polynomial_operations := polynomial_submodule_absolute_value finite_ring_family_bound

theorem finite_polynomial_ring_condition : exists_filtered_inverse_mod_prod := finite_polynomial_absolute_value_bound polynomial_algebra_criterion integer_ring_criterion

theorem prime_field_polynomial_condition_2 : filtered_inverse_mod_power_lift :=
  prime_polynomial_absolute_value finite_ring_family_bound polynomial_algebra_criterion integer_ring_criterion

theorem finite_index_bound_26 : filtration_level_bound_of_recurrence := finite_submodule_family

theorem polynomial_algebra_condition : divided_difference_filtration_and_map := polynomial_list_absolute_value integer_ring_criterion

theorem absolute_value_fintype_bound : abs_polynomial_condition_card_and_one := finite_absolute_value_condition_4

theorem absolute_value_finset_bound : bounded_sum_of_abs_add_bound := finite_absolute_value_estimate_1

theorem finite_polynomial_family_property_1 : indexed_coefficient_poly_map_and_level := polynomial_finset_property_1

theorem logarithmic_number_field_bound : place_log_sum_nat_ratio := number_field_log_bound_9

theorem polynomial_family_log_bound : place_family_condition := real_logarithm_estimate_1

theorem polynomial_family_absolute_value : exists_nat_between_exponential_bounds := real_absolute_value_estimate_1

theorem finite_polynomial_absolute_value : bounded_sum_of_nonarchimedean := by
  intro ι _ _ L _ v a ha hna i
  refine absolute_value_finset_bound ι L v a 1 1 ha le_rfl ((absolute_value_fintype_bound ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem polynomial_absolute_value_estimate : infinite_place_bound_condition := by
  intro ι _ _ L _ v a ha i
  refine absolute_value_finset_bound ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (absolute_value_fintype_bound ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem number_field_polynomial_family : exists_multiplier_with_log_bound := height_one_finset_property

theorem polynomial_field_algebra_property : residue_inv_prod_linear_factors := field_algebra_property_10

theorem finite_polynomial_algebra_property : residue_div_eq_divided_difference := field_polynomial_absolute_value polynomial_field_algebra_property

theorem polynomial_algebra_family : residue_div_mul_eq_divided_difference := polynomial_list_absolute_value_bound finite_polynomial_algebra_property

theorem finite_field_polynomial_property : rational_residue_affine_change := field_polynomial_finset_property

theorem prime_polynomial_family : witt_coordinate_difference_level_bound :=
  absolute_value_prime_polynomial_bound polynomial_atlas prime_ring_criterion prime_field_property_8 finite_ring_family_bound polynomial_algebra_criterion
    integer_ring_criterion finite_polynomial_ring_condition prime_field_polynomial_condition_2 polynomial_algebra_condition polynomial_algebra_family
    finite_field_polynomial_property finite_polynomial_family_property_1

def AlgebraFiltration.map_pow_and_aeval_of_map_mul_right {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) : AlgebraFiltration k A[X] where
  level := filtered_polynomial_submodule F
  mono := (polynomial_algebra_criterion k A F).1
  one_mem := (polynomial_algebra_criterion k A F).2.1
  mul_mem {m n a b} ha hb := (polynomial_algebra_criterion k A F).2.2 m n a b ha hb

end w_arith.scalar_extension_condition_1.FramePoleData
