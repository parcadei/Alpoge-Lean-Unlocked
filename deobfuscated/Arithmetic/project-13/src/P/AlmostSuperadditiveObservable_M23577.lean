import P.WeightedResidueSubobject_M74154
import P.HomCongruenceOfTraceNondegenerate_M55066

namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 NumberField

def AlmostSuperadditiveObservable : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (s : Pri_101.RationalUltrascale)
    (m : ℕ) (J : ℝ),
  E.PrimeListAlgorithms.CubicSplittingHeightData T s m → finite_variable_condition T → hom_congruence_of_trace_nondegenerate (polynomial_height_bound_2 T.n) (scaled_cube_pow_height_bound T.n m) F ≤ J →
    rational_scale_height_condition F T s m (scaled_cube_pow_height_bound T.n m) J

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
