import P.ResidueBasisLiftsOfInjectiveMatrix_M23379
import P.AdmissibleDegreeOfExtensionConditions_M09690

namespace w_arith

theorem bombieri_lang_height_criterion : AbcStatement_1.chart_fiber_height_condition := V.weighted_order_bound.bombieri_lang_height_of_finite_index (V.residue_basis_lifts_of_injective_matrix.mono (Set.subset_univ _))

theorem real_number_field_condition : AbcStatement_1.abc_field_inequality := V.AffineRatioCover.chart_fiber.2 bombieri_lang_height_criterion

end w_arith
