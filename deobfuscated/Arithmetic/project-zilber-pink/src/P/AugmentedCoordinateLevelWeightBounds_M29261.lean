import P.TwiceDegreeSqMulExpLogDiscriminant_M92201

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

def augmented_coordinate_level_weight_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ J / 4 →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, lie_hom_of_commutator (U j) ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
      lie_hom_of_commutator (V j) ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F)) →
    ∀ l, lie_hom_of_commutator (augmented_coordinates_1 z U V l) ≤ level_weight_1 τ l * (2 * J) ∧ level_weight_1 τ l ≤ 1 / 4

def polynomial_product_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, integral_polynomial_height_condition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * lie_hom_of_commutator (m j) ≤ 2 * J) →
    ∀ i, integral_polynomial_height_condition (polynomial_complexity_step k) Q' (2 * J) (extend_polynomial_family ρ u m i) ∧ eval (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m i) = 0

def polynomial_invariance_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      log_residue_norm (z (u j)) ≤ log_residue_norm (U j) ∧ log_residue_norm (m j) ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)) →
    (∀ j < s, g j ≤ polynomial_complexity_step k ∧
      (∀ φ : F →+* ℂ, house ((augmented_coordinates_1 z U V (sequence_windows u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((augmented_coordinates_1 z U V (sequence_windows u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (polynomial_complexity_step k : ℝ) ≤ g j * (log_residue_norm (augmented_coordinates_1 z U V (sequence_windows u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ log_residue_norm (M * ∏ j, m j) ≤ (polynomial_complexity_step k : ℝ) * (2 * J)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
