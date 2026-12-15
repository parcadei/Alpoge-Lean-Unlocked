import P.ExistsBoundedRationalWitness_M32625
import P.GeneratingSystemOfSiegelStep_M94152

set_option autoImplicit false
namespace PolynomialMethods_1
open finite_scale_index

def adjoint_translation_formula : Prop := ∀ _ : Unit, intermediate_polynomial_condition_3
theorem homogeneous_quotient_span_eq_iff (h : analytic_polynomial_data_condition_1.paired_core_condition) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (ch : E.analytic_matrix_condition_17) (pl : IntegralValuations_3.valuation_conditions_comap_iff) (en : Top.absolute_value_extension_condition) (ranked_height_criterion : has_prescribed_valuation_exponents.subfield_polynomial_condition) (S : DerivationEmbeddingInvariance) (env : RankedValueSpace.theta_relation_condition S) : adjoint_translation_formula :=
  fun _ => analytic_polynomial_data_condition_1.top h polynomial_continuity_condition_holds_1 ch pl en ranked_height_criterion ⟨S, env⟩

end PolynomialMethods_1
