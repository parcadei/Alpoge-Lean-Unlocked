module
public import P.ModularTorsionCoordinate_M25666
public import P.ExistsTopOfSmallSubmoduleCover_M49194

@[expose] public section

namespace Corollaries_1

open Matrix

theorem valuation_polynomial_property_holds : polynomial_evaluation_valuation_condition := by
  intro p _ μ M M' hp hμ h
  exact exists_matrix_factor_of_pointwise_factor μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, h_mem_1629⟩ => ⟨hU, by rw [h_mem_1629, Matrix.mulVec_mulVec]⟩

end Corollaries_1
