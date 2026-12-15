import Mathlib

namespace WronskianLattices

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def value_1 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def rooted_direction_relation (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, value_1 P x ≤ c * value_1 Q x

structure BoundedAdjointLattice (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ value_1 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, value_1 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * value_1 P x

def WronskianValuationBounds (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, value_1 P ((↑) ∘ x i) ≤ ρ

def add_two_pow_twice (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def matrix_size_bound_2 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end WronskianLattices
