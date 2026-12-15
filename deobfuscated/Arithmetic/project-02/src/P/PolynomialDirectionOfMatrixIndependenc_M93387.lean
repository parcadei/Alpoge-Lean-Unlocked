import P.WittVectorRing_M16209

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

theorem polynomial_direction_of_matrix_independence : has_independent_columns := by
  intro hb hc hw he k A B ι _ _ _ Y n Non_101 Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, exi_115⟩ := he k A B ι Y n Non_101 Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.indicator_transform_at_six
  obtain ⟨D₀, N₀, b₀⟩ := h₀.indicator_transform_at_six
  obtain ⟨D₁, N₁, b₁⟩ := h₁.indicator_transform_at_six
  obtain ⟨D₂, N₂, b₂⟩ := h₂.indicator_transform_at_six
  have up : ∀ {U E n'}, Y.SupportedCountingFunction U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.SupportedCountingFunction U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have spe_100 := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have finite_prime_condition_of_max_valuation_diff := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at exi_115 ⊢
  linear_combination 6 * e2 + spe_100 + finite_prime_condition_of_max_valuation_diff - 6 * exi_115

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
