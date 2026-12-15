import P.ListComputabilityCondition_M37643

namespace w_arith.E.PrimeListAlgorithms
open Ari_102

def computable_prime_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.AdmissibleHeightParameters → 0 < J → w_arith.E.AdmissibleExponentData T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J ≤ 1

def prime_computability_1 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def prime_computability_condition : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (w_arith.E.constantM_1 D P)

end w_arith.E.PrimeListAlgorithms
