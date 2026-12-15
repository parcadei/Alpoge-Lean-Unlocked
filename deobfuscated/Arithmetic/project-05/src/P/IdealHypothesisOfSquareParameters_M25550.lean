module
public import P.IdealHeightCondition_M76318

@[expose] public section

namespace Corollaries_1.power_nonresonance

theorem ideal_hypothesis_of_square_parameters (height_bound_prod : ideal_height_condition) (h_arg_11894 : factor_basis_bound_spec)
    (h_loc_7251 : dedekind_extension_condition_53) (helim : number_field_bound_condition_2)
    (h_loc_24360 : dedekind_finiteness_condition_2) (hprimes : number_field_sieve_condition_1)
    (hbase : number_field_extension_condition_62) (exists_square_parameter_configuration : number_field_ideal_condition_22) :
    number_field_ideal_hypothesis := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact exists_square_parameter_configuration (helim height_bound_prod h_arg_11894 (h_loc_7251 height_bound_prod)) (hprimes h_loc_24360) n ih

theorem prime_height_bound_of_finite_set (h_le_7055 : number_field_ideal_hypothesis) (height_bound_prod : ideal_height_condition)
    (h_arg_11894 : factor_basis_bound_spec) (h_loc_8295 : number_field_valuation_condition_24) (scaled_root_bound : root_height_bound_of_coeff_bound)
    (hdisc : integral_splitting_condition) (h_loc_24452 : number_field_norm_condition_4)
    (h_arg_9323 : number_field_integrality_condition_16) (hmid : ideal_height_condition_3) (h_loc_3813 : polynomial_lifting_condition)
    (h_le_8751 : finite_place_condition_9) (h_loc_11385 : number_field_integrality_condition_5) (h_arg_3707 : number_field_height_condition_35)
    (hsep : number_field_discriminant_condition_4) (hbase : radical_height_condition) (exists_square_parameter_configuration : number_field_prime_condition_4) :
    dedekind_number_field_condition_6 := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact exists_square_parameter_configuration C h_le_7055
      (h_arg_9323 C hmid h_loc_3813 (h_loc_24452 C h_le_8751 h_loc_11385 (h_loc_8295 C hC) scaled_root_bound hdisc))
      (h_arg_3707 h_arg_11894) (hsep height_bound_prod) n ih

theorem number_field_bound_of_scaled_roots (height_bound_prod : ideal_height_condition) (h_arg_11894 : factor_basis_bound_spec)
    (h_loc_7251 : dedekind_extension_condition_53) (helim : number_field_bound_condition_2)
    (h_loc_24360 : dedekind_finiteness_condition_2) (hprimes : number_field_sieve_condition_1)
    (hbase : number_field_extension_condition_62) (exists_square_parameter_configuration : number_field_ideal_condition_22)
    (h_loc_8295 : number_field_valuation_condition_24) (scaled_root_bound : root_height_bound_of_coeff_bound)
    (hdisc : integral_splitting_condition) (h_loc_24452 : number_field_norm_condition_4)
    (h_arg_9323 : number_field_integrality_condition_16) (hmid : ideal_height_condition_3) (h_loc_3813 : polynomial_lifting_condition)
    (h_le_8751 : finite_place_condition_9) (h_loc_11385 : number_field_integrality_condition_5) (h_arg_3707 : number_field_height_condition_35)
    (hsep : number_field_discriminant_condition_4) (h_arg_12550 : radical_height_condition)
    (h_arg_1234 : number_field_prime_condition_4) (h_loc_23040 : number_field_uniformity_condition_1)
    (hres : polynomial_lattice_condition_2) (hper : number_ring_arithmetic_condition_2) (htop : number_field_ideal_condition_19) :
    number_field_ideal_bound_2 :=
  htop hres hper h_loc_23040
    (prime_height_bound_of_finite_set
      (ideal_hypothesis_of_square_parameters height_bound_prod h_arg_11894 h_loc_7251 helim h_loc_24360 hprimes hbase exists_square_parameter_configuration)
      height_bound_prod h_arg_11894 h_loc_8295 scaled_root_bound hdisc h_loc_24452 h_arg_9323 hmid h_loc_3813 h_le_8751 h_loc_11385 h_arg_3707 hsep
      h_arg_12550 h_arg_1234)

end Corollaries_1.power_nonresonance
