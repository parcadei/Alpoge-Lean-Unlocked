module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

theorem prime_polynomial_nat_bound : polynomial_factor_bound_1 := by
  rintro ⟨K, hK⟩
  refine (Set.finite_Iic ⌊K ^ 4⌋₊).subset fun n ⟨h₀, h₁, h₂⟩ => ?_
  refine Nat.le_floor (le_trans ?_ (hK n h₀ h₁ h₂))
  exact_mod_cast Nat.le_succ n

end Corollaries_1
