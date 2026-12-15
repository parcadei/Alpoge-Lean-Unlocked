import P.PairEqCodeOfEquality_M90806
import P.GeneratedFunctionAlgebra_M06266
import P.ValuationParameterIff_M45628
import P.WeightedIrreducibilityBounds_M35247

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index
variable {F : Sc} {S : DerivationEmbeddingInvariance}
theorem adjoint_triple_matrix_condition (h : prime_finset_condition_6.bounded_projection_section_decomposition F) : AdjointGeneratingTriple.weighted_valuation_extension_condition_2 F := fun D R s => let ⟨m, _, E, π, ι, a, b, _⟩ := h D R s; ⟨m, E, π, ι, a, b⟩
end PolynomialMethods.J
