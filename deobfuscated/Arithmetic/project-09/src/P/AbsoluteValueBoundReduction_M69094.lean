import P.CosetDeterminantAbsoluteValueBound_M63982

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module Height AmpleCotangent_1.PolynomialHeights

open Classical in
def weighted_minor_sup_bound : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (AmpleCotangent_1.augmented_minor z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (jacobian_minor Λ z (Fin.cons z y) p.1 p.2)

def absolute_value_bound_reduction : Prop :=
  number_field_absolute_value_condition_26 → linear_forms_span_variables_of_independent → number_field_absolute_value_condition_86 → chart_change_identity → exists_normalized_basis_minor_bound → weighted_minor_sup_bound →
    homogeneous_substitution_det → effective_coset_bound_1 → absolute_value_bound_condition_12 → absolute_value_bound_10 → local_coefficient_sup_bound → quadratic_abs_bound_1 → coset_determinant_absolute_value_bound

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
