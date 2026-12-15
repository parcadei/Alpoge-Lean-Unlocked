module
public import P.LogParameterIntegrality_M95130

@[expose] public section

namespace Corollaries_1

def combinatorial_count_bound (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def combinatorial_bound (n d k : ℕ) : ℕ := n + (k - 1) * d

def admissible_counting_parameters (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ combinatorial_count_bound n d k = y ^ l

def finite_family_size_bound_3 (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end Corollaries_1
