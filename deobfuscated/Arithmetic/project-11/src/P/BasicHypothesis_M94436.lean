import P.ValuationExtensionBound_M73091
import P.IntegralMatrixWitness_M04338

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open NumberFieldPolynomials_7.FiltrationBreakpoints

def core_hypotheses : Prop := IntegralMatrixWitness w_arith.V.EffectiveForm_1.quot_of_size_height_bound

def core_compatibility_6 : Prop := IntegralMatrixWitness w_arith.V.EffectiveForm_1.Lang_1.specialized_root_height_bound

def basic_hypothesis_2 : Prop := IntegralMatrixWitness bounded_kernel_vector

def core_estimate_1 : Prop := IntegralMatrixWitness integral_mv_polynomial_bound

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
