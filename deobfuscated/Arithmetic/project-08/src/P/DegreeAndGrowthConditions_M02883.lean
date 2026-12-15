module
public import P.IteratedPderivDegreeAndBound_M24785
public import P.ConeConditionOfPrimeWindows_M51375
public import P.SumMulPderivRename_M59806
public import P.EffectiveFormBoundMono_M73923
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.DifferentialMatrixModel
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem degree_and_growth_conditions {G G' : ℕ → ℕ} (h : theta_locus_at 1 G G') :
    ((uniform_arithmetic_bounds_1 G fun g d => G (g + d)) → linear_ideal_degree_growth_condition G') ∧ (degree_height_bound_condition G G → degree_bound_condition_1 G') :=
  number_field_polynomial_system_holds polynomial_presentation_property bounded_elimination finite_type_field_condition_1 multivariate_polynomial_bound_6 G G' h

end Corollaries_1.DifferentialMatrixModel
