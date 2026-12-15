import P.PolynomialEstimateOfAuxiliaryBounds_M49199
import P.BoundedAdjoinMono_M54786
import P.TendstoOfFlatValuationTransfer_M34200
import P.MatrixDiffMono_M18961
import P.WeightSingleOne_M12773
import P.ScaledWeightEqWeights_M92547
import P.GradedWittAction_M57365
import P.TotalDegreePderivLeOfLeSucc_M33673
import P.BoundedAdjoinMono_M62281
import P.GradedWittAction_M82335
import P.TruncateEqIffCoeffEq_M53668
import P.SumCoordinateWeightsEqWeight_M29360
import P.MultivariatePolynomialConditionHolds_M36543

namespace w_arith.FixedDegree_1

theorem polynomial_reduction_condition_holds_2 : polynomial_weight_of_phase_action := fun span sub _ inverse =>
  polynomial_estimate_of_auxiliary_bounds (reduce_invariant_family span inverse) (phase_invariance_transfer span sub)
    (phase_reduction_of_specialization polynomial_factorization_spec prime_finite_family_bound positive_characteristic_specialization
      polynomial_change_of_variables_1 span sub)
    (polynomial_specialization_condition_holds_11 span (polynomial_elimination_condition_holds_4 span sub) (phase_polynomial_transfer_holds span sub)
      (polynomial_system_property_holds span sub))
    multivariate_polynomial_condition_holds_3

end w_arith.FixedDegree_1
