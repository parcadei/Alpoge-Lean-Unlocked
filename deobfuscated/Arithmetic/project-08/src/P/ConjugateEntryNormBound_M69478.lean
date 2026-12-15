module
public import P.ThetaCoefficientFormula_M41154

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def torsion_fiber_expression {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), vojta_estimate_condition (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * representation_transform ρ J (torsion_coordinate_value κ s τ) x

def integral_weierstrass_condition_1 : Prop :=
  curve_valuation_principle → modular_torsion_condition → period_representation_transform_ne_zero → weierstrass_reduction_hypothesis_3 → weierstrass_character_condition_1 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → weierstrass_degree_bound_1 ≤ p →
    2 * finrank ℚ F + 1 < p → weierstrass_reduction_condition_at_nat W p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), zmod_two_by_two_matrix_condition J → representation_transform ρ J (period_coordinate_value κ τ) ≠ 0

def cyclotomic_weierstrass_value_realization : Prop :=
  elliptic_reduction_condition_5 → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
    vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → weierstrass_reduction_condition_at_nat W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (h_loc_17680 : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ zmod_two_by_two_matrix_condition J ∧
        (∀ a : F, h_loc_17680 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_loc_17680 (z x) = μ ^ k * representation_transform ρ J (torsion_coordinate_value κ s τ) x

def weierstrass_good_reduction_condition : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * representation_transform ρ J (period_coordinate_value κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ prime_complex_subring p

def weierstrass_good_reduction : Prop := weierstrass_character_condition_1 → theta_coefficient_formula → weierstrass_good_reduction_condition

def torsion_local_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ → IsCyclotomicExtension {p} F L →
    torsion_fiber_expression W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (finite_place_order w (algebraMap F L (jInv_1 W))) - 144 * finite_place_order w (p : L) ≤
        finite_place_order w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def weierstrass_prime_reduction_1 : Prop := valuation_point_condition → weierstrass_good_reduction_condition → torsion_local_condition

def conjugate_entry_norm_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), representation_condition ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def local_curve_bound_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖period_coordinate_value κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def discriminant_eisenstein_max_lower_bound : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def torsion_global_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ → torsion_fiber_expression W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv_1 W))‖ ^ 3

def global_torsion_of_local_curve_data : Prop :=
  weierstrass_character_condition_1 → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 → theta_coefficient_formula → residue_transform_condition → conjugate_entry_norm_bound →
    local_curve_bound_2 → discriminant_eisenstein_max_lower_bound → torsion_global_condition

def modular_polynomial_of_local_curve_bounds : Prop :=
  integral_weierstrass_condition_1 → cyclotomic_weierstrass_value_realization → weierstrass_prime_reduction_1 → global_torsion_of_local_curve_data → weierstrass_good_reduction →
    prime_level_expansion_condition → residue_transform_condition → conjugate_entry_norm_bound → local_curve_bound_2 → discriminant_eisenstein_max_lower_bound →
      weierstrass_reduction_of_modular_torsion

end w_arith.Variants_1.is_surjective_mod_prime
