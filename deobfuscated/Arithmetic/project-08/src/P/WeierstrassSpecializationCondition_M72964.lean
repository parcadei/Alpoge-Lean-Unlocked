module
public import P.SubgroupFunctionTransform_M03204

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def torsion_subgroup_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W, torsion_basis_condition_1 W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galois_action_on_points W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def weierstrass_specialization_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → torsion_subgroup_condition W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (jInv_1 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) = 1 →
          subgroup_function_transform ρ H (period_coordinate_value κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (jInv_1 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → subgroup_function_transform ρ H (period_coordinate_value κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F)) →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ elliptic_prime_power_condition W p k

def weierstrass_period_condition_3 : Prop :=
  weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 → elliptic_reduction_condition_5 → weierstrass_specialization_condition

def weierstrass_lattice_condition_1 : Prop :=
  selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_character_condition_1 → weierstrass_specialization_condition → subgroup_function_transform_ne_zero → weierstrass_local_integrality → local_weierstrass_condition →
    modular_height_condition

end Corollaries_1
