import P.ExistsConjugateCompanionOfTraceZero_M97494

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Polynomial NumberField

def finsum_over_fiber_eq_base_add_ite {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((polynomial_of_tuple (IntegralPolynomialModel.projective_coefficient_polynomial d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (polynomial_of_tuple (IntegralPolynomialModel.projective_coefficient_polynomial d x₀))))

def matrix_orbit_condition {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ tuple_to_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def extended_substitution {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def archimedean_absolute_value_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    polynomial_of_tuple (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (finsum_over_fiber_eq_base_add_ite x₀ u)

def place_norm_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u f : F) ≤ 1) →
    w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ≠ 0 → padicNorm q (extended_substitution
            (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) < 1) →
        w x₀ = 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) < 1

def fiber_sum_number_field_height_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det ≠ 0

def arithmetic_abs_bound : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, finite_place_vector_condition q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      finite_place_vector_condition q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def fiber_sum_absolute_value_comparison : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ∧ ∀ b, V b l / x l =
      extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (v b) f) →
  matrix_coordinate_bound x V (s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| /
      d) - degree_cutoff d)

def arithmetic_absolute_value_bound : Prop := companion_polynomial_absolute_value_bound → absolute_value_polynomial_bound_3 → archimedean_absolute_value_bound
def place_norm_bound_of_auxiliary_conditions : Prop := companion_polynomial_absolute_value_bound → archimedean_absolute_value_bound → absolute_polynomial_bound_2 → absolute_evaluation_condition →
    place_norm_bound
def fiber_absolute_height_condition : Prop := archimedean_absolute_value_bound → fiber_sum_number_field_height_bound
def fiber_sum_absolute_value_condition_1 : Prop := place_norm_bound → fiber_sum_number_field_height_bound → arithmetic_abs_bound → fiber_sum_absolute_value_comparison
def place_absolute_value_condition : Prop := companion_polynomial_absolute_value_bound → fiber_sum_absolute_value_comparison → bounded_directional_polynomial_tests

theorem absolute_value_bound_of_places (h₀ : arithmetic_elimination_condition) (h₁ : companion_polynomial_absolute_value_bound) (h₂ : coefficient_absolute_value_bound) (h₃ : absolute_value_polynomial_condition_1)
    (h₄ : polynomial_abs_value_bound_1)
    (h₅ : absolute_value_condition_74) (h₆ : arithmetic_absolute_value_bound) (h₇ : place_norm_bound_of_auxiliary_conditions) (h₈ : fiber_absolute_height_condition)
    (h₉ : arithmetic_abs_bound)
    (h₁₀ : fiber_sum_absolute_value_condition_1) (h₁₁ : place_absolute_value_condition) : bounded_directional_polynomial_tests :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have differential_family_estimate_2 := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ differential_family_estimate_2 roots.1 roots.2) (h₈ differential_family_estimate_2) h₉)

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
