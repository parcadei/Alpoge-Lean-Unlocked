module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

theorem arithmetic_polynomial_of_place_conditions (h₂ : exists_ne_zero_theta_value) (h₃ : lang_silverman_height_condition)
    (h₄ : canonical_height_condition_1) (h₅ : volume_form_eq_sum_top_forms) (h₆ : lang_silverman_lower_bound) (h₇ : abelian_height_hypothesis)
    (h₈ : ∀ g, @lang_silverman_of_height_condition g) (h₉ : ∀ g, @arithmetic_height_hypothesis_1 g) : regular_model_local_height_majorant := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem lang_silverman_of_arithmetic_bounds (hA : regular_model_local_height_majorant) (h₁₀ : eventually_nonneg_local_height_condition)
    (h₁₁ : ∀ g, @finite_support_local_height_contribution g) : local_height_bound_and_finite_support := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end w_arith.AbelianHeights_1
