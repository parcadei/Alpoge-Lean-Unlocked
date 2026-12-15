import P.RadicalBoundOfExponentGrowth_M59412

open UniqueFactorizationMonoid

theorem abc_conjecture :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  Ari_102.natural_radical_bound
