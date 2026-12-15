import P.ExistsGeometricBoundOfGenerators_M55803
import P.ZerosOf_M12443

namespace w_arith.SearchHeights_1

open V.SchemeSetting_1

def bombieri_lang_height_of_auxiliary_conditions : Prop := bombieri_lang_height_bound_2 → REPredClosure → ComputablePredicateRules → ComputableRingExprRules → polynomial_degree_condition → projective_valuation_iso_condition →
  adjoin_condition_of_homogeneous_separation → bombieri_lang_height_condition_21

end w_arith.SearchHeights_1
