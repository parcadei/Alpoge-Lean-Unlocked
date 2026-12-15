module
public import P.FgAdjoinAndIsTranscendenceBasis_M24409
public import P.IntegralCoefficientBounds_M95185

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

def uniform_integer_condition (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def field_polynomial_bound_condition_2 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → integer_ideal_condition (f.eval (i : ℤ))

def diagonal_bound_condition (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def auxiliary_polynomial_bound_condition (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def nonsquare_polynomial_test_bound (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def fixed_number_field_bound (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def diagonal_bound_1 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := unimodular_lift_bound_2 (specialize_arithmetic_bound C) 5

def number_field_degree_bound_4 (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → discriminant_error_bound (rational_auxiliary_polynomial_1 J) d 1 fun L => L / d + (G g : ℝ)

def number_field_polynomial_bound_condition : Prop := ∀ G G', Lift G G' → uniform_arithmetic_growth_condition G → number_field_degree_bound_4 G'

def number_field_root_bound_1 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ arithmetic_parameter_condition_3 D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def number_field_degree_condition_2 : Prop := ∀ G G', Lift G G' → number_field_degree_bound_4 G → number_field_root_bound_1 G'

def number_field_polynomial_bound_91 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      arithmetic_parameter_condition_3 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def number_field_coefficient_condition_4 : Prop := ∀ G G', Lift G G' → number_field_root_bound_1 G → number_field_polynomial_bound_91 G'

def uniform_solution_bound (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      arithmetic_parameter_condition_3 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def number_field_polynomial_condition_15 : Prop := ∀ G G', Lift G G' → number_field_polynomial_bound_91 G → uniform_solution_bound G'

def number_field_polynomial_bound_40 : Prop :=
  ∀ G, uniform_solution_bound G → field_polynomial_bound_condition_2 G ∧ uniform_integer_condition (G 2)

def number_field_polynomial_estimate_46 : Prop := ∀ G, uniform_solution_bound G → diagonal_bound_condition G

def number_field_polynomial_criterion_21 : Prop :=
  ∀ G G', Lift G G' → uniform_solution_bound G → auxiliary_polynomial_bound_condition G' ∧ fixed_number_field_bound (G' 3)

end Corollaries_1.NumberFieldPolynomials_4
