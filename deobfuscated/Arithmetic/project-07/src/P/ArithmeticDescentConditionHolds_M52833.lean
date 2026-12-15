module

public import P.ArithmeticDescentCondition_M28911
public import P.NonscalarPeriodMatrixComparison_M21254
public import P.TracelessMatrixResidueConstraint_M47969

@[expose] public section

namespace Corollaries_1

theorem arithmetic_descent_condition_holds : arithmetic_descent_condition_2 := by
  intro p hp l mul_map_div_of_fixed A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ h_loc_23242
  exact finite_measure_condition_2.nonscalar_period_matrix_comparison hp.out mul_map_div_of_fixed hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ h_loc_23242

theorem modular_matrix_theorem : number_field_bound_condition := by
  intro p hp l _ A hA hs τ hτ J c blo_104 hc h_loc_16765 a
  exact finite_measure_condition_2.traceless_matrix_residue_constraint hp.out hA hs hτ blo_104 hc h_loc_16765 a

end Corollaries_1
