import P.ConstantSizeC_M35199

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def differential_extension_condition_2 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → quadratic_update_recursive_bound l M ≤ quadratic_update_recursive_bound l' M') ∧
  ∀ l M, quadratic_update_recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l)

end w_arith.ConstantTuple_1
