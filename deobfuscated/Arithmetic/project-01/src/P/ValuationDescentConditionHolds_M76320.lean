import P.EtaleSolutionProductRatio_M43977
import P.ArithmeticCompatibilityOfThreeComparis_M97993

set_option autoImplicit false
namespace UniformBounds_1.ValuedPolynomialExtensions_1
open DynamicalSetting_1 (base_field)

theorem valuation_descent_condition_holds : UniformBounds_1.valuation_descent_condition_2 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ norm_bound_operator_action sub top ch complex_block_matrix eventually_zero_of_wronskian_eq_zero symplectic_comparison_of_auxiliary_bounds hρ γ hγ v wed_100
  letI : Algebra base_field K := ((algebraMap F K).comp (algebraMap base_field F)).toAlgebra
  haveI : IsScalarTower base_field F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower base_field K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply base_field F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact IteratedIdealBounds.multiplicative_filtration_bound_1 tb f g (fun _ m => Submodule.subset_span m) norm_bound_operator_action.one.1 norm_bound_operator_action.mul norm_bound_operator_action.wr norm_bound_operator_action.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 complex_block_matrix eventually_zero_of_wronskian_eq_zero symplectic_comparison_of_auxiliary_bounds.2 hρ γ hγ v wed_100

end UniformBounds_1.ValuedPolynomialExtensions_1
