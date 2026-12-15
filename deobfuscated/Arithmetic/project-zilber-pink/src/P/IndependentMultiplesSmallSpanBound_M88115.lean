import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
namespace finite_scale_index.BinaryPolynomial_1
def independent_multiples_small_span_bound : Prop := Lie.universal_directional_condition fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.CompatibleValuationFamily H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.filtration_data_of_injective_cast b 𝔲, μ ≠ 0) → H ≤ 𝔲.normalizer →
    (∀ N W : Submodule ℂ 𝔤, (∀ z : 𝔤, (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a ∈ N, ⁅z, a⁆ ∈ N) →
      (∀ a ∈ N, ∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ⁅z, a⁆ = 0 → a ∈ W) → N ≤ W) ∨
    ∃ ν ∈ H, Lie.exists_base_coordinates_of_galois_stable_line ν = ⊤ ∧ Lie.exists_base_coordinates_of_galois_stable_line ((2 : ℂ)⁻¹ • ν) = 𝔲.toSubmodule ⊔ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule
def bounded_trace_matrix_reduction : Prop := Lie.universal_directional_condition fun {𝔤 _ _ H _} b => Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  ∀ x ∈ H, ∀ y ∈ H, LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x → LieAlgebra.ad ℂ 𝔤 y ^ 3 = LieAlgebra.ad ℂ 𝔤 y →
    killingForm ℂ 𝔤 x y = 0 → x = 0 ∨ y = 0
end finite_scale_index.BinaryPolynomial_1
