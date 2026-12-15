module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 AbcStatement_1 IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def local_representation_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : Corollaries_1.weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T

def local_representation_of_serre_uniformity : Prop := torsion_basis_product_formula → local_representation_condition

def matrix_eq_one_of_pow_eq_one_and_signed_commute : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), zmod_two_by_two_matrix_condition J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def elliptic_torsion_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), zmod_two_by_two_matrix_condition J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def weierstrass_extension_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → weierstrass_reduction_condition_at_nat W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      finite_place_order w (jInv_1 W) < 0 → (p : ℤ) ∣ finite_place_order w (jInv_1 W)

def weierstrass_good_reduction_condition_1 : Prop :=
  serre_uniformity_question_3 → torsion_basis_product_formula → local_representation_condition → matrix_eq_one_of_pow_eq_one_and_signed_commute → weierstrass_extension_condition

def weierstrass_descent_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → finite_place_order w x < 0 → (p : ℤ) ∣ finite_place_order w x) →
      arithmetic_height x ≤ 1 / p * ht x + log p

def residue_lifting_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : Corollaries_1.weierstrass_representation_space W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galois_action_on_points W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ finite_place_order w (jInv_1 W) → (12 : ℤ) ∣ finite_place_order w W.Δ

def elliptic_coordinate_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → weierstrass_reduction_condition_at_nat W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ finite_place_order w (jInv_1 W) → 3 ∣ finite_place_order w W.Δ

def elliptic_dedekind_condition : Prop :=
  residue_lifting_condition → local_representation_condition → elliptic_torsion_condition → elliptic_reduction_condition_5 → selected_levels_weight_existence →
    local_number_field_valuation_condition → weierstrass_reduction_hypothesis_3 → elliptic_coordinate_condition

end w_arith.Variants_1.is_surjective_mod_prime
