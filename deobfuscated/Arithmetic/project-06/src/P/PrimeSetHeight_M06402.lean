module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def prime_set_height {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def exceptional_primes_1 {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (finite_place_order v j = 1 ∨ finite_place_order v j = 2 ∨ finite_place_order v (j - 1728) = 1)}

def bounded_exceptional_primes {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -finite_place_order v j ∧ -finite_place_order v j < M}

def dedekind_field_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → logarithmicRadical_1 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + prime_set_height (exceptional_primes_1 n j) +
      prime_set_height (bounded_exceptional_primes n M j) + 2 * log 1728

def j_height_bound_of_prime_set_estimate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), number_field_height_bound_with_two_constants F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    prime_set_height (exceptional_primes_1 n j) + prime_set_height (bounded_exceptional_primes n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end Corollaries_1
