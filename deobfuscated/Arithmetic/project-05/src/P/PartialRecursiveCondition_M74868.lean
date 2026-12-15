module
public import P.HomogeneousFamilyGrowthBound_M37195
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

def partial_recursive_condition : Prop := ∀ B : ℕ → ℕ → ℕ, Computable₂ B → Computable₂ (homogeneous_family_growth_bound B)

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
