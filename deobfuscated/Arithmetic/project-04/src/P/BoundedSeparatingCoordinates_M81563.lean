import P.ScaleDominates_M61470
import P.ExistsUniformValuationBoundOfIsAlgebra_M37428

set_option autoImplicit false
namespace UniformPoints_1.FiniteFieldGenerators_1.C
open DynamicalSetting_1 (base_field)

theorem bounded_separating_coordinates : UniformPoints_1.C.intermediate_field_valuation_extension_condition_4 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac h_ne_zero_998 ⟨o, top, q, X, ch, local_orbit_comparison⟩ hb symplectic_comparison_of_auxiliary_bounds
  letI : Algebra base_field K := ((algebraMap F K).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply base_field F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact prime_specialization_of_uniformizer ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 h_ne_zero_998 o top (fun _ => rfl) ch local_orbit_comparison hb symplectic_comparison_of_auxiliary_bounds.2

end UniformPoints_1.FiniteFieldGenerators_1.C
