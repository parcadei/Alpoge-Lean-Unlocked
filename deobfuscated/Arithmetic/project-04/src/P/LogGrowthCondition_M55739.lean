import P.PolynomialRelationCondition_M15334
import P.ModelLiftingPrinciples_M77279

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

def log_growth_condition (G : ℕ → ℕ) : Prop :=
  polynomial_submodule_integrality_condition.height_bound_with_error (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def real_log_bound_1 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → MonotoneChainCompleteness.ArithmeticValuations.global_height_condition_5 → ∀ G G',
  Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → HeightTransfer_1.differential_point_height_condition G → log_derivative_unit_det_criterion.log_derivative_mem_valuation_subring G → integral_extension_condition_16 G'

def logarithmic_bound_lift : Prop := AffineRatioCover.arithmetic_mv_polynomial_condition_1 → DenseRationalPlaceSystem.number_field_absolute_value_condition_12 → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → Pol_100.EquivariantRadialContraction G → exists_common_form_multiplier G →
    (polynomial_submodule_integrality_condition.degree_height_condition_1 G₀ → error_exponent_add_div_condition G') ∧ (log_growth_condition G₀ → log_power_error_exponent G')

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
