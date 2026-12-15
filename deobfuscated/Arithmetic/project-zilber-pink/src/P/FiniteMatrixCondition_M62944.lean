module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def exists_double_period_translation_1 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), Siegel_1 τ →
    theta_data_equivalent 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • weierstrass_uniformization_point τ p q

def finite_matrix_condition_6 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel_1 τ →
    theta_data_equivalent N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • weierstrass_uniformization_point τ p q

def finite_matrix_relation_condition : Prop :=
  exists_double_period_translation_1 → uniformization_differentiability_condition → finite_matrix_condition_6

end w_arith.AbelianHeights_1
