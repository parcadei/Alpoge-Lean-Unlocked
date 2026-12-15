module
public import P.ComplexPolynomialCondition_M07633

@[expose] public section

noncomputable section

namespace w_arith.PolynomialConjugates

open Polynomial Real Module NumberField IsDedekindDomain AbcStatement_1

def dedekind_prime_condition_29 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → is_root_family p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (four_point_expression (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (four_point_expression (α i) (α j) (α k) (α l) - 1) = 1

def dedekind_norm_bound_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    logarithmicRadical_1 x ≤ log |(D : ℝ)|

def log_embedding_le_height : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def dedekind_discriminant_bound : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      is_root_family p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        is_root_family p fun i => σ (α i)

def dedekind_place_condition_9 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), EtaleSolution d ε A → A ≤ A' → EtaleSolution d ε A'

def dedekind_extension_condition_4 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → EtaleSolution d 1 A) → log_discr_bound_of_polynomial_roots →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, is_root_family p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖four_point_expression (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def dedekind_place_condition : Prop :=
  dedekind_discriminant_bound → complex_polynomial_condition_3 → dedekind_prime_condition_29 → dedekind_norm_bound_1 → log_embedding_le_height →
    dedekind_extension_condition_4

def dedekind_height_condition_39 : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    dimension_scale_bound n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ intermediate_field_constant n A * |(D : ℝ)| ^ intermediate_field_threshold n A

def number_field_place_condition_21 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → EtaleSolution d 1 A) → log_discr_bound_of_polynomial_roots →
    gl_equivalent_polynomial_discriminant_bound n (intermediate_field_constant n A) (intermediate_field_threshold n A)

def dedekind_valuation_condition_12 : Prop := complex_root_condition → dedekind_extension_condition_4 → dedekind_height_condition_39 → number_field_place_condition_21

def dedekind_place_bound_2 : Prop := gl_equivalent_polynomial_discriminant_bound 2 1 1

def dedekind_extension_bound_1 : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), gl_equivalent_polynomial_discriminant_bound n C e → 0 ≤ C → C ≤ C' → e ≤ e' → gl_equivalent_polynomial_discriminant_bound n C' e'

def dedekind_divisor_condition : Prop :=
  dedekind_place_bound_2 → dedekind_place_condition_9 → number_field_place_condition_21 → Uniform_1 → log_discr_bound_of_polynomial_roots → intermediate_field_lift_condition

def dedekind_degree_condition_5 : Prop :=
  dedekind_place_bound_2 → dedekind_place_condition_9 → dedekind_extension_bound_1 → number_field_place_condition_21 → rational_abc_inequality_4 → log_discr_bound_of_polynomial_roots →
    intermediate_field_restriction_condition_1

end w_arith.PolynomialConjugates
