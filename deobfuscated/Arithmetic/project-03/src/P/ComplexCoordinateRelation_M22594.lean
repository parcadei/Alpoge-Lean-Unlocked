import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

namespace TupleClosureAxioms

open NumberField int_106 PairedCoreHypotheses Matrix Complex MvPolynomial

def complex_coordinate_relation {ι : Type} (x y : ι → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ x = c • y

end TupleClosureAxioms
