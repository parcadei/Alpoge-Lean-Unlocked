import P.PolynomialAtlasHypotheses_M38138
import P.FilterCondition_M91195
import P.Core_M51285

namespace w_arith.G
open Ari_102

theorem exponent_growth : exponent_growth_condition :=
  let ⟨c⟩ := PolynomialEliminationData.filter_condition.nonempty_closed_flat_family
  FiniteConfigurations.lifted_constraint_subspace c

end w_arith.G
