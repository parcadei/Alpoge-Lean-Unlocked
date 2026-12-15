module
public import P.DegreeHeightCondition_M54094
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1
open Fintype (card)

def collapse_dual_numbers {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def uniform_error_bound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, Bounded_1 (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent_1 (collapse_dual_numbers R) x v →
      Exceptional_1 (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
        adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def polynomial_exponent_condition (E : ℕ → ℕ → ℕ) : Prop :=
  uniform_error_bound (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def degree_growth_bound (a β : ℕ) : ℕ := tower_1 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def degree_growth_exponent_condition : Prop := polynomial_exponent_condition degree_growth_bound

def arithmetic_dimension_bound (g : ℕ) : ℕ := tower_1 5 (10 ^ 8 * (g + 1) ^ 3)

def dual_number_arithmetic_polynomial_condition : Prop := EffectiveHeightBounds.degree_height_bound_condition arithmetic_dimension_bound arithmetic_dimension_bound ∧ EffectiveHeightBounds.uniform_growth_condition_3 arithmetic_dimension_bound arithmetic_dimension_bound

end w_arith.V.number_field_polynomial_2
