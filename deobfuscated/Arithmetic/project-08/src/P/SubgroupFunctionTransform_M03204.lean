module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def special_linear_subgroup_condition (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def subgroup_function_transform (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), tensor_action_1 ρ g φ

def weierstrass_prime_condition_9 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    torsion_basis_condition_1 W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_points W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def elliptic_galois_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → curve_level_bound ≤ p → special_linear_subgroup_condition H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def elliptic_torsion_condition_2 : Prop := dedekind_weierstrass_condition → elliptic_galois_condition_1

def subgroup_function_transform_ne_zero : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), curve_level_bound ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → special_linear_subgroup_condition H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → subgroup_function_transform ρ H (period_coordinate_value κ τ) ≠ 0

def elliptic_galois_condition : Prop :=
  elliptic_galois_condition_1 → weierstrass_character_condition_1 → valuation_point_condition → subgroup_function_transform_ne_zero

def weierstrass_local_integrality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    weierstrass_prime_condition_9 W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F)

def elliptic_character_condition : Prop :=
  serre_uniformity_4 → serre_uniformity_statement → torsion_basis_product_formula → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition →
    weierstrass_reduction_hypothesis_3 → weierstrass_local_integrality

def local_weierstrass_condition : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), curve_level_bound ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → modular_weight_condition_1 n κ → representation_condition ρ → ρ (-1) * ρ (-1) = 1 →
    tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ → special_linear_subgroup_condition H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → subgroup_function_transform ρ H (period_coordinate_value κ τ) ≠ 0

def elliptic_local_condition_1 : Prop := weierstrass_reduction_condition → local_weierstrass_condition

def elliptic_arithmetic_condition_1 : Prop :=
  selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 →
    elliptic_reduction_condition_5 → subgroup_function_transform_ne_zero → weierstrass_local_integrality → local_weierstrass_condition →
      modular_height_condition

end Corollaries_1
