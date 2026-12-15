import P.InvariantSiegelFamily_M40294
import P.MemOfCoordinateExtension_M91594

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem

variable (G G' : ℕ → ℕ)

def error_exponent_condition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → Specialises_1 X.y y →
    Exceptional_1 (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      finite_place_set_weight (exceptional_places y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def error_exponent_add_div_condition : Prop := error_exponent_condition (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def log_power_error_exponent : Prop := error_exponent_condition (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def polynomial_relation_condition_1 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : CharZeroCoordinateData d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.Inv_100 s X.y ∧
    Specialises_1 X.y y ∧ ¬ Exceptional_1 (G^[9] s) (y ∘ X.T)

def local_section_analytic_derivative_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  vector_height y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    exceptional_places y' = exceptional_places y ∧ vector_height y ≤ logHeight y' + finrank ℚ F

def number_field_height_bound_condition : Prop := independent_specialization → coordinate_condition_of_specialization → FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 →
  ∀ G, Num_100 G → Pol_100.EquivariantRadialContraction G → polynomial_relation_condition_1 G (jump_1 G)
def logarithmic_growth_lift : Prop := number_field_absolute_value_condition_12 → local_section_analytic_derivative_condition_1 → ∀ G G₁ G', Num_100 G → Lift G₁ G' → polynomial_relation_condition_1 G G₁ →
  error_exponent_add_div_condition G → four_term_bounds vector_height_discriminant_bound G'
def four_term_bounds_of_polynomial_relation : Prop := number_field_absolute_value_condition_12 → local_section_analytic_derivative_condition_1 → ∀ G G₁ G', Num_100 G → Lift G₁ G' → polynomial_relation_condition_1 G G₁ →
  log_power_error_exponent G → four_term_bounds (fun d _ => local_valuation_condition_4 d) G'

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
