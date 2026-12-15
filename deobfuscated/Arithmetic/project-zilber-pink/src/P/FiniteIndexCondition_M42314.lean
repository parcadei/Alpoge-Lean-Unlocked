import P.SpecialLocusHeightBoundCondition_M12759

set_option autoImplicit false
namespace PolynomialMethods
open finite_scale_index

def finite_index_condition_23 : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ Γ, sta_100 L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) ζ,
  BoundedFormSystem L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) s ζ → ∃ ξ, BoundedFormSystem L J₀ θ (Γ ⊓ norm_kronecker_eq_mul L J₀ M) (exists_integral_lift_of_integer s) ξ ∧
    complex_coefficient_growth L J₀ θ Γ ξ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s)) ∧ level_degree_bound L J₀ θ M (fun ω => exists_integral_lift_of_integer (ω + exists_integral_lift_of_integer s)) ∧
      special_locus_height_bound_condition L J₀ θ Γ fun b => exists_integral_lift_of_integer^[12] (b + s)

end PolynomialMethods
