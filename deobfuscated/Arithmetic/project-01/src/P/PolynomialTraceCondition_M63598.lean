module
public import P.AnalyticMatrixBoundTransfer_M01925
public import P.WeierstrassUniformizationPoint_M60445

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def polynomial_trace_condition_2 : Prop :=
  differentiable_family_condition_5 → arithmetic_analytic_condition

def homogeneous_extension_condition : Prop :=
  differential_comparison_condition_3 → theta_values_up_to_scalar

def polynomial_saturation_condition_1 : Prop :=
  smooth_extension_condition → arithmetic_analytic_condition

end w_arith.AbelianHeights_1
