module
public import P.ComplexLevelCoefficient_M43957
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField

def local_polynomial_arithmetic_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      matrix_congruence_condition_1 M γ → Siegel_1 τ →
        period_relation_ideal ℂ (RingHom.id ℂ) (siegel_action γ τ) M = period_relation_ideal ℂ (RingHom.id ℂ) τ M

def polynomial_arithmetic_constraint : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def height_parameter_condition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def polynomial_descent_condition_2 : Prop :=
  polynomial_arithmetic_constraint → height_parameter_condition_2

def global_polynomial_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → theta_value_at_level M τ ≠ 0

def number_field_polynomial_hypothesis_8 : Prop :=
  exists_compatible_nonzero_theta_value → global_polynomial_condition

def number_field_polynomial_condition_145 : Prop :=
  global_polynomial_condition →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → positive_level_condition g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → siegel_action_of_period_relation g M) →
    local_polynomial_arithmetic_condition → height_parameter_condition_2 → arithmetic_measure_condition_2

end w_arith.AbelianHeights_1
