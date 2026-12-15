import P.WittWeightMatrix_M64578

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1

theorem prime_residue_of_congruence (h₁ : weighted_residue_eval_val_eq) (h₂ : weighted_residue_eval_valuation_eq) : polynomial_family_condition_18 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc int_109 hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc int_109 hw
  obtain ⟨E', hle_121, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hle_121

end w_arith.AllDegreesForm_1.CMFieldProperties_1
