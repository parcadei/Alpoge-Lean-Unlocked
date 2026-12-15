module
public import P.MatrixSplittingConditions_M06465

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Module Polynomial

def number_field_polynomial_property_34 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def linear_factor_prod_normalization : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, field_tuple_condition ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * specialized_monomial_linear_map ρ ((x - a 0) / (a 1 - a 0))

def number_field_polynomial_condition_176 : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def field_polynomial_bound_condition : Prop :=
  number_field_polynomial_property_34 → linear_factor_prod_normalization → number_field_polynomial_condition_176 → (∀ N k e : ℕ, Hyperbolic_1 N (k + 2) → MatrixSplittingConditions N k e) →
    dedekind_extension_condition_16

end w_arith.quadratic_field_conjugate_height_bound
