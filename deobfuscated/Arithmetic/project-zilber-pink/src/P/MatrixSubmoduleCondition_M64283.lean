import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
namespace finite_scale_index.BinaryPolynomial_1
def matrix_submodule_condition_28 : Prop := Lie.universal_directional_condition fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.CompatibleValuationFamily H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.filtration_data_of_injective_cast b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end finite_scale_index.BinaryPolynomial_1
