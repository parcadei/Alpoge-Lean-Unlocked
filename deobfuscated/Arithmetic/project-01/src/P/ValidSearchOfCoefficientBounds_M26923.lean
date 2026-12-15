import P.DifferentialMembershipIff_M91202
import P.IntegralBasisCoordinateBound_M40271

namespace ArithmeticLattices

open NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

theorem valid_search_of_coefficient_bounds {e C} (h : NumberFieldPolynomials_2.degree_coefficient_bounds e C) : is_valid_search_procedure fun T δ b => .some (explicit_constant_candidates T e C δ b) :=
  exists_integral_abelian_variety_output fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, exists_compatible_presentation_candidate e C h K n β T t δ b o i⟩

end ArithmeticLattices
