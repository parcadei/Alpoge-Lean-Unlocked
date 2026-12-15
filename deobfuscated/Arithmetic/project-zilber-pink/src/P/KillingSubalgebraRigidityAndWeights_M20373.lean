import P.FiniteIndexSpanCondition_M63912

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1

def killing_subalgebra_rigidity_and_weights : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲]
  (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜, LieGeneratingWeights 𝔥 𝓜 → LieAlgebra.IsKilling ℂ 𝔥 ∧ (∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x) ∧
    ∀ (𝔳 : Type) [LieRing 𝔳] [LieAlgebra ℂ 𝔳] (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳), Function.Surjective π → LieGeneratingWeights (𝔥.map π) (π '' 𝓜)
def invariant_dimension_or_centralizer_inclusion : Prop := Lie.universal_directional_condition fun {𝔤 _ _ H _} _ => ∀ (𝔲 : LieSubalgebra ℂ 𝔤) (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜,
  LieAlgebra.IsKilling ℂ 𝔲 → LieGeneratingWeights 𝔥 𝓜 → Lie.CompatibleValuationFamily H 𝔲 → Lie.CompatibleValuationFamily H (𝔥.map 𝔲.incl) →
  (∀ μ ∈ 𝓜, μ.1 ∈ H ∧ LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) →
  (∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) →
  (∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a : 𝔤, ⁅z, a⁆ = 0 → (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0) →
  4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤) ∨ ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0
def ideal_submodule_of_uniform_valuations : Prop := polynomial_valuation_condition_2 → killing_subalgebra_rigidity_and_weights → Lie.dynkin_type_classification → Lie.integral_commutator_matrix_condition → Lie.uniform_valuative_condition → invariant_dimension_or_centralizer_inclusion
def ideal_submodule_condition : Prop := polynomial_arithmetic_valuation_condition → invariant_dimension_or_centralizer_inclusion → differential_locus_condition

end finite_scale_index.BinaryPolynomial_1
