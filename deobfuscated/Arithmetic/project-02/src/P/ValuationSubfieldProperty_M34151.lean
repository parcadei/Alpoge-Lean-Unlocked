import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_subfield_property : valuation_lifting_condition_4 := fun hA L Ω _ _ _ t ht b =>
  ⟨ht.char, ht.is_alg_closed_1, ht.closed, b.2.1, (hA.mean L Ω t ht).residue b, b.exists_prime_lt_one_of_log_sum⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
