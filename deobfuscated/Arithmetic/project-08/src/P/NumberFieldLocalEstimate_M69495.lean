module
public import P.TorsionValue_M53530
public import P.ModularFormOfCuspExpansions_M09017

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def number_field_local_estimate_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * torsion_value τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ prime_complex_subring p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def number_field_local_condition_16 : Prop := modular_form_of_cusp_expansions → number_field_local_estimate_3

def number_field_global_estimate : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : prime_complex_subring p →+* K)
      (u : (Fin 3 → ZMod p) → prime_complex_subring p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, tensor_action_1 ρ (g * γ) (fun y => (residue_triple_sum n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = torsion_value τ a + torsion_value τ b → φ y = torsion_value τ a * torsion_value τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, tensor_action_1 ρ g (period_coordinate_value κ τ) ≠ 0

def number_field_global_condition_1 : Prop :=
  weierstrass_character_condition_1 → valuation_point_condition → number_field_local_estimate_3 → number_field_extension_condition_3 → modular_form_of_cusp_expansions →
    number_field_tower_bound → number_field_valuation_condition_213 → number_field_ramification_condition_1 → number_field_global_estimate

def number_field_valuation_condition_8 : Prop :=
  number_field_global_estimate → local_torsion_condition → weierstrass_character_condition_1 → elliptic_valuation_condition

end Corollaries_1
