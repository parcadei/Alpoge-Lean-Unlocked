import P.ExceptionalPlaceBound_M18744
import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

def theta_coordinate_products {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def theta_polynomial_distinct_linear_factors : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (theta_coordinate_products n u).Monic ∧
  (theta_coordinate_products n u).natDegree = n + 1 ∧ (theta_coordinate_products n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ theta_coordinate_products n (algebraMap F E u) = ∏ i, (X - C (α i)))

def number_field_integral_element_condition : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → theta_coordinate_products n u = ∏ i, (X - C (α i)) → w K ≤ eq_pairing_of_step_bounds w.1 α

def integral_root_height_lower_bound : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → theta_coordinate_products n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ vector_height α

def exceptional_places_bound : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ iterated_derivative_bound (theta_coordinate_products n u) w}.Finite ∧ finite_place_set_weight {w | ¬ iterated_derivative_bound (theta_coordinate_products n u) w} ≤ finrank ℚ F * Real.log m

def has_integral_model : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def exists_nonzero_unit_weight_parametrization (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def number_field_integrality_condition_10 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  exists_nonzero_unit_weight_parametrization e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def root_nonvanishing_and_norm_separation : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  exists_nonzero_unit_weight_parametrization e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def has_integral_solution_1 : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * exists_nonzero_unit_weight_parametrization e t

def polynomial_size_discriminant_and_root_bounds : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def integral_height_condition_11 : Prop := absolute_value_bound_condition_1 → theta_polynomial_distinct_linear_factors

def number_field_integrality_condition_9 : Prop := absolute_value_bound_condition_1 → theta_polynomial_distinct_linear_factors → number_field_integral_element_condition

def number_field_integrality_condition_2 : Prop := number_field_integral_element_condition → integral_root_height_lower_bound

def integral_height_condition_8 : Prop := number_field_absolute_value_condition_12 → theta_polynomial_distinct_linear_factors → exceptional_places_bound

def number_field_valuation_hypothesis_6 : Prop := theta_polynomial_distinct_linear_factors → integral_root_height_lower_bound → exceptional_places_bound → exceptional_place_bound

def integral_extension_bound_condition : Prop := theta_polynomial_distinct_linear_factors → integral_root_height_lower_bound → exceptional_places_bound → has_integral_model → bounded_bad_places_discriminant

def integral_number_field_criterion : Prop := absolute_value_bound_condition_1 → number_field_integrality_condition_10 → root_nonvanishing_and_norm_separation → has_integral_solution_1 → polynomial_size_discriminant_and_root_bounds

def number_field_integrality_condition_31 : Prop := polynomial_size_discriminant_and_root_bounds → odd_degree_large_discriminant_root_gap

def number_field_integrality_condition_36 : Prop := absolute_value_bound_condition_1 → polynomial_size_discriminant_and_root_bounds → odd_degree_root_approximation

structure ModelLiftingPrinciples : Prop where
  weighted_extension_data : has_integral_model
  weighted_polynomial_data : number_field_integrality_condition_10
  order_polynomial_model : root_nonvanishing_and_norm_separation
  weighted_order_certificate : has_integral_solution_1
  integrality_condition_2 : integral_height_condition_11
  integral_condition : number_field_integrality_condition_9
  integrality_condition_1 : number_field_integrality_condition_2
  integral_extension_condition_45 : integral_height_condition_8
  integral_valuation_condition_1 : number_field_valuation_hypothesis_6
  integral_extension_condition_25 : integral_extension_bound_condition
  integral_element_bound_1 : integral_number_field_criterion
  integer_ring_condition_1 : number_field_integrality_condition_31
  integral_compatibility : number_field_integrality_condition_36

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (h₁ : absolute_value_bound_condition_1) (h₂ : number_field_absolute_value_condition_12) :
    exceptional_place_bound ∧ bounded_bad_places_discriminant ∧ odd_degree_large_discriminant_root_gap ∧ odd_degree_root_approximation := by
  have integrality_condition_2 := s.integrality_condition_2 h₁
  have integral_condition := s.integral_condition h₁ integrality_condition_2
  have integrality_condition_1 := s.integrality_condition_1 integral_condition
  have integral_extension_condition_45 := s.integral_extension_condition_45 h₂ integrality_condition_2
  have integral_valuation_condition_1 := s.integral_valuation_condition_1 integrality_condition_2 integrality_condition_1 integral_extension_condition_45
  have integral_extension_condition_25 := s.integral_extension_condition_25 integrality_condition_2 integrality_condition_1 integral_extension_condition_45 s.weighted_extension_data
  have integral_element_bound_1 := s.integral_element_bound_1 h₁ s.weighted_polynomial_data s.order_polynomial_model s.weighted_order_certificate
  have integer_ring_condition_1 := s.integer_ring_condition_1 integral_element_bound_1
  have integral_compatibility := s.integral_compatibility h₁ integral_element_bound_1
  exact ⟨integral_valuation_condition_1, integral_extension_condition_25, integer_ring_condition_1, integral_compatibility⟩

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
