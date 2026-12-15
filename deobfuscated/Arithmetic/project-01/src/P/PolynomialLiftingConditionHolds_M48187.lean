import P.WittEvaluationMulMem_M45171
import P.PowMemWittEvaluationSubmodule_M31750
import P.DistLeOfRareResidueError_M49658
import P.FgAdjoinAndIsTranscendenceBasis_M72076
import P.TeichmullerMulCoeff_M94167
import P.Closed_M38155
import P.PolynomialFiltrationPropertyHolds_M30861

namespace w_arith.FixedDegree_1

theorem polynomial_lifting_condition_holds_2 : polynomial_homogeneity_of_phase_action := fun span sub lin =>
  prime_matrix_condition_of_elimination span
    (endpoint_estimate_condition_holds span lin (polynomial_transform_estimate sub) (polynomial_atlas_condition_holds_3 span sub (mul_114 span sub)))
    (shift_polynomial_criterion span sub) (polynomial_filtration_property_holds span sub)

end w_arith.FixedDegree_1
