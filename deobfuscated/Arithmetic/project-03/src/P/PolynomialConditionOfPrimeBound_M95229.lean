module
public import P.FinrankRestrictSupport_M87136

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

theorem polynomial_condition_of_prime_bound_1 (hC : adjoint_approximation_count_lt_weight_count) : uniform_degree_bound_of_ridout_inequality := fun n d e ν hn he hν hc =>
  exists_relation_of_card_lt n d e ν fun p _ => hC p n d e ν hn he hν hc

end w_arith.Roth_1
