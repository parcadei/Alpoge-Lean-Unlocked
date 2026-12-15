module
public import P.EtaleSolution_M71087

@[expose] public section

namespace normalized_j_radical_bound

open NumberField IsDedekindDomain Real Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

noncomputable def finite_place_order (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def prime_set_height (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def exceptional_primes_1 (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (finite_place_order v j = 1 ∨ finite_place_order v j = 2 ∨ finite_place_order v (j - 1728) = 1)}

def bounded_exceptional_primes (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -finite_place_order v j ∧ -finite_place_order v j < M}

def number_field_estimate (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical_1 x + c

end normalized_j_radical_bound
