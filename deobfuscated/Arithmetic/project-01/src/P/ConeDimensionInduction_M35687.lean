module
public import P.WeightedNormMulLe_M37356

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem cone_dimension_induction (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.LatticeThetaFunction g M ∧ P 𝒞 g (g * matrix_size_bound_3 g - 2) b)
    (h_loc_2874 : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.affine_chart_data g e b) : exists_theta_cone_with_affine_chart := by
  intro g hg
  obtain ⟨M₀, h_loc_3537, h⟩ := hcone g hg
  refine ⟨M₀, h_loc_3537, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, h_loc_2874 𝒞 g _ b (by omega) hP⟩

end w_arith.AbelianHeights_1
