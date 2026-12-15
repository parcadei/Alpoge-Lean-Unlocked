import P.NumberFieldPolynomialOfPrimeConditions_M27366
import P.NonemptyEventualResidueModel_M79333
import P.FilterCondition_M91195
import P.Core_M51285

namespace w_arith.G
open Ari_102

theorem exponent_growth : exponent_growth_condition :=
  let ⟨c⟩ := PolynomialEliminationData.filter_condition.nonempty_closed_flat_family
  FiniteConfigurations.lifted_constraint_subspace c

theorem polynomial_of_prime_power_measure (hD : determinant_product_condition_3 Pri_101.canonical_determinant_equations) (hW : determinant_product_condition Pri_101.canonical_determinant_equations)
    (hA : determinant_product_lift_condition Pri_101.canonical_determinant_equations) (hR : determinant_system_condition Pri_101.canonical_determinant_equations) (hB : determinant_product_residue_condition_1 Pri_101.canonical_determinant_equations) : exists_polynomial_trace_realization_2 :=
  prime_power_residue_estimate (fun R _ => nonempty_eventual_residue_model exponent_growth R) hD hW hA hR hB

end w_arith.G
