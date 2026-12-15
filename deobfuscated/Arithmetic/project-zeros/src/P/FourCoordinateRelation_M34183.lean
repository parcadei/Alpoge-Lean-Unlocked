module

public import P.IdealCharacterData_M79029

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def four_coordinate_relation (c : IdealCharacterData K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.ideal_character_condition then s - 1 else 1) * c.ideal_character_series_1 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def ideal_character_level_condition (c : IdealCharacterData K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end IdealCharacterData

def ideal_character_four_coordinate_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : IdealCharacterData K), c.four_coordinate_relation

namespace two_operator_vanishing_principle.InvariantOrthogonalityConditions

def complex_function_condition_1 (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end two_operator_vanishing_principle.InvariantOrthogonalityConditions

end ExtendedRiemannHypothesis_1
