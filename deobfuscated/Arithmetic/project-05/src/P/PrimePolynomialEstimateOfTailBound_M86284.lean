module
public import P.PrimeFactorCondition_M77324

@[expose] public section

namespace Corollaries_1.power_nonresonance

theorem prime_polynomial_estimate_of_tail_bound (h_loc_9115 : prime_lifting_condition_1)
    (hroots : number_field_ideal_condition_4) (hmid : ideal_height_condition_3) (h_loc_3813 : polynomial_lifting_condition)
    (hbounds : polynomial_prime_distribution) (hsep : prime_value_condition_2)
    (h_loc_16619 : prime_polynomial_bound_9) (h_arg_307 : prime_polynomial_uniformity_condition)
    (h_loc_2391 : polynomial_prime_condition_2) (htail : polynomial_prime_condition)
    (htop : prime_polynomial_hypothesis) : prime_factor_condition :=
  htop (h_arg_307 h_loc_9115 hroots) h_loc_2391 (htail h_loc_9115 hmid h_loc_3813 (h_loc_16619 hbounds hsep))

theorem prime_polynomial_condition_of_height_bound (h_loc_9115 : prime_lifting_condition_1)
    (hroots : number_field_ideal_condition_4) (hei_109 : polynomial_prime_condition_3) :
    polynomial_sieve_density_lower_bound :=
  hei_109 h_loc_9115 hroots

theorem prime_polynomial_condition_of_weight_bound (h_loc_24452 : prime_factor_condition)
    (hei_109 : polynomial_sieve_density_lower_bound) (weight_difference_bound : prime_polynomial_hypothesis_4) :
    prime_polynomial_condition_3 :=
  weight_difference_bound h_loc_24452 hei_109

theorem prime_polynomial_condition_of_square_bound (h_loc_24452 : prime_factor_condition)
    (com_102 : auxiliary_dedekind_bound_condition) (hsq : prime_polynomial_property_4) :
    prime_degree_cutoff_of_uniform_bound :=
  hsq h_loc_24452 com_102

theorem prime_polynomial_density_reduction (hsq : prime_degree_cutoff_of_uniform_bound)
    (bounded_field_representation_one : prime_polynomial_global_condition) : prime_factor_condition_2 :=
  bounded_field_representation_one hsq

end Corollaries_1.power_nonresonance
