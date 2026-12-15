import P.HomogeneousEliminationData_M64548

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix
variable {g : ℕ}

abbrev IntegralLieBracketBasis (g : ℕ) := power_series_order_ideal g → ℤ
def map_aeval_eq_zero_of_ker_le (a b : IntegralLieBracketBasis g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def weighted_product_bound (m : power_series_order_ideal g → Fin 2) : IntegralLieBracketBasis g := fun i => ((m i : ℕ) : ℤ)
def exists_combined_theta_data (n : IntegralLieBracketBasis g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure DerivationEmbeddingInvariance {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : IntegralLieBracketBasis g → F) : Prop where
  z0 : ζ 0 = 1
  normalized_inverse_data_add_1 : ∀ a b, ζ (a + b) = ζ a * ζ b
  zeta_four_mul_sq_eq_neg_one : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  eve_101 : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * exists_combined_theta_data n + 2 * h * map_aeval_eq_zero_of_ker_le n a) * u a
  riemann_theta_addition : ∃ s : (power_series_order_ideal g → Fin 2) → ℤ, ∀ a b c d y : IntegralLieBracketBasis g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : power_series_order_ideal g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * map_aeval_eq_zero_of_ker_le y (weighted_product_bound m)) *
      (u (a + y + h • weighted_product_bound m) * u (b + y + h • weighted_product_bound m) * u (c + y + h • weighted_product_bound m) * u (d + y + h • weighted_product_bound m))
def vanishes_on_lifts {F : Type} [CommRing F] (h : ℤ) (u : IntegralLieBracketBasis g → F) : Prop := ∀ a, ∃ m : IntegralLieBracketBasis g, u (a + h • m) ≠ 0
def satisfies_hypersurface_equations {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def not_mem_of_residue_relations (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def theta_coefficient_1 (h : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : ℂ := exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / (2 * h)
def valuative_matrix_condition_2 : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ exi_130 g, DerivationEmbeddingInvariance h (not_mem_of_residue_relations h) (theta_coefficient_1 h τ) ∧ vanishes_on_lifts h (theta_coefficient_1 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : IntegralLieBracketBasis g → F) (a : IntegralLieBracketBasis g) : Prop := ∀ m : IntegralLieBracketBasis g, v (u (a + h • m)) ≤ v (u a)
def Num_100 (v : Valuation F Γ) (l : ℤ) (u : IntegralLieBracketBasis g → F) : Prop :=
  ∀ c : IntegralLieBracketBasis g, v (u (l • c)) ≤ 1 ∧ ∃ m : IntegralLieBracketBasis g, v (u (l • c + (2 * l) • m)) = 1
def preserves_valuation_subring (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end SiegelGeometry.weighted_degree_sequence_condition
