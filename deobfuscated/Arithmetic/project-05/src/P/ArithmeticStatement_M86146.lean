module
public import P.ModifyIdeal_M58571
public import P.IntegerExponentCondition_M05909

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def arithmetic_statement : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def arithmetic_principle : Prop := characteristic_locus_condition → arithmetic_statement

end w_arith.FiniteIndexFilters
