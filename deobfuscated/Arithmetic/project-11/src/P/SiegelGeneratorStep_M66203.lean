import P.Bounded_M51105

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

def power_growth_bound (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def is_monotone_majorant (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, power_growth_bound a b ≤ G b

def SiegelGeneratorStep (a : ℕ) (G G' : ℕ → ℕ) : Prop := is_monotone_majorant a G ∧ ∀ b, G^[9] b ≤ G' b

def siegel_generator_iteration_bounds : Prop := ∀ a : ℕ, is_monotone_majorant a (power_growth_bound a) ∧
  (∀ i b, (power_growth_bound a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, is_monotone_majorant a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → SiegelGeneratorStep a G^[9 ^ i] G'

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
