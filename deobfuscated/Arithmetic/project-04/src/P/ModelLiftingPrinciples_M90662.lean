import P.SubmoduleLeOfPrimeScale_M94074
import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

open NumberField Height Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.Curves_1
open DenseRationalPlaceSystem

def finite_place_weight_support_and_height : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ finite_place_tuple_weight α v) ∧ {v | finite_place_tuple_weight α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * submodule_le_of_prime_scale α ≤ d * vector_height α

def number_field_polynomial_condition_72 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ finite_place_polynomial_condition m f w}.Finite ∧ ∀ w, finite_place_polynomial_condition m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def arithmetic_polynomial_bound_12 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → is_root_family g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    finite_place_tuple_weight β v = (v g.leadingCoeff)⁻¹

def number_field_polynomial_degree_condition_2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ exists_field_extension_of_integral E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * finite_place_set_weight S ≤ ∑ᶠ v, u v

def number_field_polynomial_bound_2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    finite_place_set_weight {w | ¬ iterated_derivative_bound f w} ≤ finite_place_set_weight {w | ¬ finite_place_polynomial_condition m f w} + submodule_le_of_prime_scale α / m / finrank F E

def arithmetic_degree_condition_5 : Prop := absolute_value_bound_condition_1 → number_field_polynomial_condition_72

def arithmetic_polynomial_condition_116 : Prop := absolute_value_bound_condition_1 → arithmetic_polynomial_bound_12

def arithmetic_root_condition_1 : Prop := absolute_value_bound_condition_1 → number_field_absolute_value_condition_12 → absolute_value_estimate_condition_1 → finite_place_weight_support_and_height → number_field_polynomial_condition_72 →
    arithmetic_polynomial_bound_12 → number_field_polynomial_degree_condition_2 → number_field_polynomial_bound_2

def number_field_polynomial_condition_30 : Prop := number_field_absolute_value_condition_12 → finite_place_weight_support_and_height → number_field_polynomial_bound_2 → sharp_mordell_condition → polynomial_condition_over_number_fields_2

def number_field_polynomial_criterion_1 : Prop := binary_form_solution_log_bound_1 → binary_form_power_value_height_bound

structure ModelLiftingPrinciples : Prop where
  number_field_polynomial_data_3 : finite_place_weight_support_and_height
  dedekind_number_field_data : number_field_polynomial_degree_condition_2
  number_field_polynomial_eq : arithmetic_degree_condition_5
  number_field_absolute_value_eq : arithmetic_polynomial_condition_116
  polynomial_degree_eq : arithmetic_root_condition_1
  number_field_polynomial_1 : number_field_polynomial_condition_30
  number_field_mv_polynomial : number_field_polynomial_criterion_1

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (h₁ : absolute_value_bound_condition_1) (h₂ : number_field_absolute_value_condition_12) (h₃ : absolute_value_estimate_condition_1) (h₄ : sharp_mordell_condition) (h₅ : binary_form_solution_log_bound_1) :
    polynomial_condition_over_number_fields_2 ∧ binary_form_power_value_height_bound := by
  have number_field_polynomial_eq := s.number_field_polynomial_eq h₁
  have number_field_absolute_value_eq := s.number_field_absolute_value_eq h₁
  have polynomial_degree_eq := s.polynomial_degree_eq h₁ h₂ h₃ s.number_field_polynomial_data_3 number_field_polynomial_eq number_field_absolute_value_eq s.dedekind_number_field_data
  have number_field_polynomial_1 := s.number_field_polynomial_1 h₂ s.number_field_polynomial_data_3 polynomial_degree_eq h₄
  have number_field_mv_polynomial := s.number_field_mv_polynomial h₅
  exact ⟨number_field_polynomial_1, number_field_mv_polynomial⟩

end w_arith.PolynomialLinearAlgebra_1.Curves_1
