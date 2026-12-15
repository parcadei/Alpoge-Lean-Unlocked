module
public import P.GrowthBoundCondition_M23405
public import P.IntegerExponentCondition_M05909

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

def computable_cardinality_bound_1 (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def finite_search_threshold (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def finite_search_condition_1 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def fermat_exponent_cutoff : Prop :=
  ∀ K : ℕ → ℕ, growth_bound_condition K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def finite_computability_condition : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def finite_enumeration_complete : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    integer_exponent_condition ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def finite_search_condition_2 : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def finite_check_correct : Prop :=
  ∀ κ C : ℕ, primitive_zero_sum_radical_bound_1 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    integer_exponent_condition ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def effective_finite_count_threshold : Prop :=
  finite_search_condition_1 → fermat_exponent_cutoff → finite_computability_condition → finite_enumeration_complete →
    finite_search_condition_2 → finite_check_correct →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), growth_bound_condition K → primitive_zero_sum_radical_bound_1 4 κ C →
      finite_search_threshold (computable_cardinality_bound_1 (K 0) κ C)

def finite_computation_condition_1 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => computable_cardinality_bound_1 p.1 p.2.1 p.2.2

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
