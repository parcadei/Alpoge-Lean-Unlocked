import P.ExistsNonzeroEvalFactor_M91206
import P.MonicDecompositionUnique_M97877

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem intermediate_field_derivation_criterion : intermediate_derivation_extension := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨exists_unique_monic_decomposition hF hA hk hφ hf,
    fun _ _ _ T hM => inner_product_change_basis ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.exists_nonzero_eval_factor hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => monic_decomposition_unique hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
