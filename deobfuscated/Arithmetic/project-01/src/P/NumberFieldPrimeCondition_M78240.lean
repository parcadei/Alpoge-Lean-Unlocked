module
public import P.Subfields_M51584

@[expose] public section

namespace CountingFields_1
open NumberField Module

def number_field_prime_condition_65 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  AtMost_1 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

end CountingFields_1
