module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

def special_linear_fiber_first_column_injective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ special_linear_fiber J, ∀ g' ∈ special_linear_fiber J, g 0 0 = g' 0 0 → g 1 0 = g' 1 0 → g = g'

def prime_character_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    J 1 0 ≠ 0 → ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((special_linear_fiber J).filter fun g => a * g 0 0 + b = c * g 1 0).card ≤ 4

def isotropic_vectors_mod_odd_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ ν : ZMod p → Fin 3 → ZMod p,
    (∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0) ∧ ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t

def isotropic_triple_not_in_span : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u₁ finite_index_system_data u₃ : Fin 3 → ZMod p, u₁ ⬝ᵥ u₁ = 0 → finite_index_system_data ⬝ᵥ finite_index_system_data = 0 →
    u₃ ⬝ᵥ u₃ = 0 → (∀ a : ZMod p, finite_index_system_data ≠ a • u₁) → (∀ a : ZMod p, u₃ ≠ a • u₁) →
      (∀ a : ZMod p, u₃ ≠ a • finite_index_system_data) → ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • finite_index_system_data

def prime_residue_condition_95 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 10 ^ 4 ≤ p → ∀ V : Finset (Fin 3 → ZMod p), V.card ≤ 36 →
    ∃ ν ν' : Fin 3 → ZMod p, ν ≠ 0 ∧ ν ⬝ᵥ ν = 0 ∧ ν ⬝ᵥ ν' = 0 ∧ ν' ⬝ᵥ ν' ≠ 0 ∧
      (∀ w : Fin 3 → ZMod p, w ⬝ᵥ ν = 0 → w ⬝ᵥ ν' = 0 → ∃ l : ZMod p, w = l • ν) ∧
      ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, ν ≠ a • v + b • v'

def prime_residue_of_congruence_and_modulus : Prop := isotropic_vectors_mod_odd_prime → isotropic_triple_not_in_span → prime_residue_condition_95

def residue_action_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ special_linear_fiber J, ∀ g' ∈ special_linear_fiber J, ∀ v v' : Fin 3 → ZMod p, v ⬝ᵥ v ≠ 0 →
      v' ⬝ᵥ v' = v ⬝ᵥ v → g 1 0 ≠ 0 → g' 1 0 ≠ 0 → g 0 0 / g 1 0 = g' 0 0 / g' 1 0 →
        (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' → (g' = g ∧ v' = v) ∨ (g' = -g ∧ v' = -v)

def residue_action_of_prime_congruence : Prop := special_linear_fiber_first_column_injective → residue_action_condition

def prime_matrix_condition_39 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (ι : Type) (S : Finset ι)
    (f a b : ι → ZMod p) (c : ι → K) (R : ℕ), ψ ≠ 1 → (R + 1) ^ 2 ^ R < p →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → a i = a j → b i = b j → i = j) →
    (∀ z : ZMod p, (S.filter fun i => f i = z).card ≤ R) →
    (∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0) → ∀ i ∈ S, c i = 0

def prime_residue_condition_22 : Prop := dedekind_weierstrass_condition → prime_matrix_condition_39

def prime_residue_matrix_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → weierstrass_degree_bound_1 ≤ p →
    J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → s ⊆ special_linear_fiber J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def prime_residue_field_condition : Prop :=
  prime_character_condition → prime_residue_condition_95 → residue_action_condition → prime_matrix_condition_39 → prime_residue_matrix_condition_2

end w_arith.Variants_1.is_surjective_mod_prime
