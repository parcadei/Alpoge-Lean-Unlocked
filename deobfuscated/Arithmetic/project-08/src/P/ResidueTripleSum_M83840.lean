module
public import P.SubgroupFunctionTransform_M03204

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def residue_triple_sum (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def dedekind_field_condition_54 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : prime_complex_subring p →+* K)
      (u : (Fin 3 → ZMod p) → prime_complex_subring p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, tensor_action_1 ρ (g * γ) (fun y => (residue_triple_sum n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, tensor_action_1 ρ g (period_coordinate_value κ τ) ≠ 0

def number_field_model_condition_2 : Prop := weierstrass_character_condition_1 → valuation_point_condition → dedekind_field_condition_54

def field_local_bound_condition : Prop :=
  dedekind_field_condition_54 → elliptic_galois_condition_1 → weierstrass_character_condition_1 → subgroup_function_transform_ne_zero

def field_global_bound_condition : Prop := dedekind_field_condition_54 → modular_discriminant_condition → weierstrass_character_condition_1 → curve_valuation_principle

end Corollaries_1
