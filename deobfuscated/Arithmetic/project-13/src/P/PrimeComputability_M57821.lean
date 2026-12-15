import P.ListComputabilityCondition_M37643

namespace w_arith.E.PrimeListAlgorithms
open Ari_102

def prime_computability_1 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end w_arith.E.PrimeListAlgorithms
