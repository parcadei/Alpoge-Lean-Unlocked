import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.FieldRangeLeOfRatiosGenerate_M31174
import P.PeriodicRelationOfCoefficients_M25011
import P.ExistsAlgClosedValuationExtension_M72762
import P.EncardBoundedPolynomialPairsLe_M23734

namespace w_arith

theorem arithmetic_polynomial_holds : exists_polynomial_trace_realization_2 :=
  G.polynomial_of_prime_power_measure (G.prime_power_residue_of_principles G.prime_residue_principles) (G.determinant_product_residue_condition _)
    (G.determinant_product_congruence _) (G.determinant_system_condition_holds _) (B.determinant_system_residue_property _)

end w_arith
