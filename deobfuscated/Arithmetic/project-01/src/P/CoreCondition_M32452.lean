module
public import P.SeparatingIntegralElement_M44104

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def core_condition : Prop :=
  ∀ T C : ℕ → ℕ, polynomial_growth_condition_10 T C →
    polynomial_parameter_bounds (iterated_degree_bound_of_nat_map T) (two_function_iteration_bound T C)
      (fun _ _ => 0)

end w_arith.AbelianHeights_1
