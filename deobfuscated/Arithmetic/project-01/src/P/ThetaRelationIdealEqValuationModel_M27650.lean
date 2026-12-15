import Mathlib
import P.CompatibleValuationFamily_M23467
import P.FiniteFamilyCoeffIntegrality_M59529
import P.ValuationResidueOfMem_M29415

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425
noncomputable section

theorem theta_relation_ideal_eq_valuation_model (S : DerivationEmbeddingInvariance base_field) (V : ValuationSubring base_field) : theta_relation_ideal_1 S V = valuation_ideal_model V S.I := rfl

end
end ValuedFieldExtensions_6
