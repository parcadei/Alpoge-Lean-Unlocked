import P.CommonFormallyEtaleHypersurfaceChart_M43593

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top
open Matrix Lie

def exists_full_vector_pair_same_mu : Prop := ∀ m (L' : IntegralLieBracket m), ∀ J' ∈ homogeneous_system_of_integral_extension L', ∀ E' r A (P' : ComplexVectorPairData L' J' E' (r := r) A ⊤) E, complex_matrix_function_condition E' → complex_matrix_function_condition E → E' ≤ E →
  ∃ (n : ℕ) (L : IntegralLieBracket n) (φ : Matrix (Fin n) (Fin m) ℤ), TaggedMatrixPreservation L L' φ ∧ graph_coordinates φ *ᵥ J' ∈ homogeneous_system_of_integral_extension L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : transform_compatible n ℚ) (x : complex_coordinate_condition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : ComplexVectorPairData L (graph_coordinates φ *ᵥ J') E A ⊤, P.Full_1 ∧ P.μ = P'.μ
theorem extension_of_matrix_hypotheses (h : exists_full_vector_pair_same_mu) : intermediate_field_matrix_condition_4 := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end finite_scale_index.Top
