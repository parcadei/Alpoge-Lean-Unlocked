module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def residue_class_series (M : ℕ) (r : ZMod M) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0

def residue_matrix_condition_4 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] ModularGroup.T) τ = residue_character_1 (x ⬝ᵥ x) * torsion_coordinate_value κ s τ x

def period_coordinate_integral_q_expansion : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    modular_weight_condition_1 n κ → ∀ x : Fin 3 → ZMod p, ∃ b : ℕ → ℤ,
      (∀ τ : ℍ, Summable (fun m => ‖(b m : ℂ) * Function.Periodic.qParam p τ ^ m‖) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (period_coordinate_value κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def euler_product_integer_series_expansion : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ q : ℂ, ‖q‖ < 1 →
    Summable (fun m => ‖(c m : ℂ) * q ^ m‖) ∧
      HasSum (fun m => (c m : ℂ) * q ^ m) (∏' m : ℕ, (1 - q ^ (m + 1)))

def prime_residue_condition_41 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (torsion_coordinate_value κ s τ x) ∧
      HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
        (period_coordinate_value κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def theta_coordinates_ne_zero : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    modular_weight_condition_1 n κ → ∃ (x : Fin 3 → ZMod p) (τ : ℍ), period_coordinate_value κ τ x ≠ 0

def theta_inversion_formula : Prop :=
  ∀ (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ), 0 < τ.im →
    residue_class_series M r (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
      ∑ t : ZMod M, ZMod.stdAddChar (r * t) * residue_class_series M t τ

def residue_matrix_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), (∀ v w, κ (v + 24 • w) = κ v) →
    ∀ (τ : ℍ) (x : Fin 3 → ZMod p), period_coordinate_value κ τ x = ∑ c : Fin 3 → ZMod (24 * p),
      if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
        κ (fun i => ((c i).val : ℤ)) * ∏ i, residue_class_series (24 * p) (c i) τ else 0

def residue_action_condition_1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    modular_weight_condition_1 n κ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      period_coordinate_value κ (ModularGroup.S • τ) x = C * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
        ∑ y : Fin 3 → ZMod p, residue_character_1 (-2 * (x ⬝ᵥ y)) * period_coordinate_value κ τ y

def residue_orbit_bound : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] ModularGroup.S) τ =
        C * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
          (torsion_coordinate_value κ s τ) x

def tensor_action_mul_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ), tensor_action_1 ρ (g * h) φ = tensor_action_1 ρ g (tensor_action_1 ρ h φ)

def slash_action_equivariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (F : (Fin 3 → ZMod p) → ℍ → ℂ) (C : ℂ), (∃ x τ, F x τ ≠ 0) →
    (∀ x τ, (F x ∣[k] ModularGroup.T) τ =
      tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) (fun y => F y τ) x) →
    (∀ x τ, (F x ∣[k] ModularGroup.S) τ =
      C * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) (fun y => F y τ) x) →
    ∀ (γ : SL(2, ℤ)) x τ, (F x ∣[k] γ) τ =
      tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

def prime_residue_condition_82 : Prop :=
  residue_matrix_condition_4 → residue_orbit_bound → prime_residue_condition_41 → theta_coordinates_ne_zero → slash_action_equivariance → weierstrass_character_condition_1

end w_arith.Variants_1.is_surjective_mod_prime
