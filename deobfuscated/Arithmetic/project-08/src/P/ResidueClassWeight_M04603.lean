module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Real UpperHalfPlane Corollaries_1
open scoped Classical

noncomputable def residue_class_weight (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def sum_norm_modular_residue_le_weight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ≤ residue_class_weight c (2 * π * τ.im / (48 * p))

def modular_square_sum_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    residue_class_weight c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2

def prime_residue_condition_96 : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    residue_class_weight c β ^ 2 ≤ 4 * (1 + 1 / √β) * residue_class_weight c (2 * β)

def prime_residue_estimate_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖modular_residue_value c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2

def modular_prime_relation : Prop := sum_norm_modular_residue_le_weight → modular_square_sum_bound → prime_residue_condition_96 → prime_residue_estimate_9

def modular_character_sum_expansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    character_sum (modular_residue_value c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def residue_field_condition_6 : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def prime_residue_criterion_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖character_sum (modular_residue_value c τ) a b‖ ≤ (∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def prime_residue_criterion_of_square_sum_bound : Prop := modular_character_sum_expansion → residue_field_condition_6 → modular_square_sum_bound → prime_residue_criterion_12

def modular_residue_hypothesis : Prop := prime_residue_estimate_9 → prime_residue_criterion_12 → Corollaries_1.weierstrass_reduction_condition

end w_arith.Variants_1.is_surjective_mod_prime
