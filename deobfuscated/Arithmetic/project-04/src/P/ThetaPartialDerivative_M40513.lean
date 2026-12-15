module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def theta_series_lattice_term (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def weighted_degree_1 (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def theta_multiderivative_term (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, weighted_degree_1 s (fun j => n j + a j) * theta_series_lattice_term τ z fun j => n j + a j

def theta_derivative_term_1 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, weighted_degree_1 s (fun j => u j + M * k j) * theta_series_lattice_term τ z fun j => u j + M * k j

def theta_partial_derivative (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) : ℂ :=
  theta_multiderivative_term s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def period_matrix_bound (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def period_matrix_bound_1 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  Siegel_1 τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def characteristic_compatibility {M : ℕ} (c : Der_100 g M) (s : Der_100 g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def rank_transform_condition {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) : Prop :=
  ∀ s, characteristic_compatibility (σ s) s

def theta_level_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g 2 → Der_100 g M) : ℂ :=
  ∏ s, theta_value_at_level M τ (σ s)

end w_arith.AbelianHeights_1
