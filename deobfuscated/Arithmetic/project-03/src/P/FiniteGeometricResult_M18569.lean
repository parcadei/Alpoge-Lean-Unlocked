import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.SubmoduleTopologyProperty_M42673
import P.ExistsSectionDerivativeMatrix_M15157
import P.AnalyticLocalSection_M34617

namespace PairedCoreHypotheses

open int_106 Filter Topology CategoryTheory AlgebraicGeometry Limits EffectiveFaltings_1 GeometricLimits Matrix TensorProduct AnalyticGeometry
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem finite_geometric_result : dedekind_arithmetic_condition_69 := fun _ _ _ _ _ τ _ h => (AnalyticGeometry.prime_specialization_of_uniformizer h).2.1 τ

end PairedCoreHypotheses
