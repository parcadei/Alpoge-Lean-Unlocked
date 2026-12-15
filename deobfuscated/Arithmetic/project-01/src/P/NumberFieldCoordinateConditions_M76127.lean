import P.DifferentialMembershipIff_M91202
import P.NumberFieldHeightImplication_M90026
import P.TupleHeightWeight_M75772

namespace NumberFieldEmbeddings_1.Closed_1

def Num_100 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump_1 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def faltings_coset_bound (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open denominator_number_field_valuation_condition in
def uniform_mordell_count : Prop := ∀ G, Num_100 G →
  (∀ g d k, triple_growth_bound G (faltings_coset_bound G) (g, d, k) ≤ jump_1^[2] G (g + d + k)) ∧
  (∀ g d, torsionBound_1 G (faltings_coset_bound G) g d ≤ jump_1^[2] G (g + d)) ∧
  (∀ b n, let S := field_complexity_bound b n (recursive_integrality_bound G (faltings_coset_bound G) b)
    (field_degree_bound_1 b S).factorial + field_degree_bound_2 b n S + field_degree_bound_3 b n S +
      ArithmeticLattices.exponent_threshold G (faltings_coset_bound G) b n ≤ jump_1^[2] G (b + n)) ∧
  (∀ g k N n, iterated_family_bound G (faltings_coset_bound G) g k N n ≤ jump_1^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, computation_limit e C g N d ≤ jump_1^[2] G (g + N + d)

end NumberFieldEmbeddings_1.Closed_1
