import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.DirichletConditionOfFaithfulCharacters_M44197
import P.ProdSubOneMem_M73807
import P.BoxAddMultiple_M33510
import P.GaloisConditionOfDirichletSeries_M53564

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

theorem dirichlet_series_condition_of_stronger (hH : ideal_character_series_continuation) : dirichlet_series_condition_1 :=
  dirichlet_condition_of_faithful_characters fun K M _ _ _ _ _ _ ψ hψ =>
    ideal_bound_of_injective_character hH galois_integrality_condition (galois_condition_of_dirichlet_series hH) K M ψ hψ

end two_operator_vanishing_principle

end Deduction_1
