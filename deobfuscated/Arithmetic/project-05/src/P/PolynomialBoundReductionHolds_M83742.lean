module
public import P.UniformBoundOnCompactFlats_M47693
public import P.PolynomialConditionOfGroupLift_M72210

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1

theorem polynomial_bound_reduction_holds : polynomial_bound_reduction := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, h_le_7006, hT₁, hφ₁, hX₁⟩ := X.smooth_polynomial_group_lift hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, h_loc_17569, hφ, h0, hΛ, hmo⟩ := X₁.polynomial_condition_of_group_lift hF h_le_7006 hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, h_loc_17569, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end Corollaries_1.LogCotangent_1
