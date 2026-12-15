module
public import P.ValuationExtensionBound_M61112
public import P.IntegralMatrixWitness_M46906

@[expose] public section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses

def core_hypotheses : Prop := IntegralMatrixWitness quot_of_size_height_bound

def core_compatibility_6 : Prop := IntegralMatrixWitness Lang_1.specialized_root_height_bound

def basic_hypothesis_2 : Prop := IntegralMatrixWitness bounded_kernel_vector

def core_estimate_1 : Prop := IntegralMatrixWitness integral_mv_polynomial_bound

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
