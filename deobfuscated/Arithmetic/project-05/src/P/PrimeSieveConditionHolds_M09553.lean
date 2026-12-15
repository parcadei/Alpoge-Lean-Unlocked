module

public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem prime_sieve_condition_holds : prime_sieve_condition := by
  intro ε K K' hK h a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans (mul_le_mul_of_nonneg_right hK (by positivity))

end Corollaries_1
