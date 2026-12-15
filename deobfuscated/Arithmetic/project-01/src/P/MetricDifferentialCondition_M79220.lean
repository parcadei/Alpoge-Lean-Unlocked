import Mathlib
import P.NumberFieldCoordinateConditions_M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.MatrixDifferential_1

open Metric

def metric_differential_condition_1 : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f matrix_point_compatibility → (∀ u ∈ matrix_point_compatibility, f (u + 1) = f u) →
    (∀ u ∈ matrix_point_compatibility, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ matrix_point_compatibility, g (eval_product_coeff_relation u) = f u

end EllipticFunctionArithmetic.I.MatrixDifferential_1
