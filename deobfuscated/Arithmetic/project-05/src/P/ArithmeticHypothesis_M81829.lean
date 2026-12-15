module
public import P.SzpiroIndex_M26041

@[expose] public section

namespace Corollaries_1

def arithmetic_hypothesis_2 : Prop :=
  ∀ C : ℕ → ℕ, unary_szpiro_bound C → szpiro_pair_power_inequality (1 / 50) (C 1)

end Corollaries_1
