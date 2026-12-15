module
public import P.CoordinateMinor_M82343
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V.EffectiveForm_1

def arithmetic_growth_condition_5 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), Tangent_1 ρ x v →
      Exceptional_1 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def local_polynomial_bound_1 : Prop := arithmetic_growth_condition_5 fun g => tower_1 3 (10 ^ 15 * (g + 1) ^ 5)

def number_field_polynomial_condition_224 : Prop :=
  height_bound_or_relation (fun g => tower_1 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => tower_1 4 (10 ^ 18 * (g + 1) ^ 10)

end w_arith.V.CoprimeSumHypotheses
