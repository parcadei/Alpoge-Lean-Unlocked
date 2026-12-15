module
public import P.PrimeSetHeight_M06402
public import P.PrimeSetHeightTransfer_M69698

@[expose] public section

namespace Corollaries_1

theorem number_field_bound_5 : dedekind_field_condition_1 :=
  fun _ _ _ _ _ _ hj0 hj1 abv_100 hn hM => normalized_j_radical_bound.height_le_prime_heights_add_log hj0 hj1 abv_100 hn hM

theorem j_height_upper_bound : j_height_bound_of_prime_set_estimate :=
  fun _ _ _ _ _ habc hκ _ _ _ _ hj0 hj1 abv_100 hn hM hE hθ =>
    normalized_j_radical_bound.prime_set_height_transfer habc hκ hj0 hj1 abv_100 hn hM hE hθ

end Corollaries_1
