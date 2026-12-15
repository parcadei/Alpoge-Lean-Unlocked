import P.NumberFieldZetaCondition_M78878

set_option autoImplicit false
namespace PolynomialMethods
open finite_scale_index

def finite_index_condition_7 : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) ζ, ProjectiveImageCriterion L J₀ θ M s ζ →
  derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n (exists_integral_lift_of_integer s)) (exists_integral_lift_of_integer s) ∧ coefficient_growth_condition L J₀ θ M (fun ω => exists_integral_lift_of_integer (ω + s)) ∧ degree_sequence_condition L J₀ θ M fun b => exists_integral_lift_of_integer^[12] (b + s)

end PolynomialMethods
