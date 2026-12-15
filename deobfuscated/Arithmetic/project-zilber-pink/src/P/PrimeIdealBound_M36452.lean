module
public import P.IteratedPolynomialSize_M05609

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height MvPolynomial

def polynomial_size_triangle_inequality : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q

def polynomial_size_submultiplicative : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q

def dedekind_arithmetic_condition_36 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), iterated_polynomial_size (homogeneousComponent n P) ≤ iterated_polynomial_size P

def prime_ideal_dedekind_local_condition : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, iterated_polynomial_size (f v) ≤ L) → iterated_polynomial_size (bind₁ f G) ≤ iterated_polynomial_size G * L ^ G.totalDegree

def dedekind_local_of_polynomial_size_bounds : Prop := polynomial_size_triangle_inequality → polynomial_size_submultiplicative → prime_ideal_dedekind_local_condition

def bounded_finset_prod_of_bounded : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, w_arith.V.EffectiveForm_1.Bounded_1 (g i) (f i)) →
      w_arith.V.EffectiveForm_1.Bounded_1 (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def prime_measure_reduction : Prop := polynomial_size_submultiplicative → bounded_finset_prod_of_bounded

def number_field_ideal_condition_2 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ iterated_polynomial_size P * R ^ P.totalDegree

def dedekind_valuation_hypothesis_2 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def number_field_ramification_condition_2 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (iterated_polynomial_size P : ℝ) ≤ (M : ℝ) ^ n * V

def prime_ideal_bound_1 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
