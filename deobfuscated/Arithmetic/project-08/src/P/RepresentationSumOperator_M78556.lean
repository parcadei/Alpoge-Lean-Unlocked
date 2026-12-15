module
public import P.ConjugateEntryNormBound_M69478

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def representation_sum_operator {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, tensor_action_1 ρ g φ

def torsion_orbit_expression {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), vojta_estimate_condition (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * representation_sum_operator ρ S (torsion_coordinate_value κ s τ) x

def weierstrass_integrality_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), representation_condition ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h_loc_17680 : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, h_loc_17680 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_loc_17680 (z x) = representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def weierstrass_height_comparison_2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ →
    representation_condition ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * representation_sum_operator ρ S (period_coordinate_value κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ prime_complex_subring p

def weierstrass_log_height_condition : Prop := weierstrass_character_condition_1 → theta_coefficient_formula → weierstrass_height_comparison_2

def weierstrass_local_condition_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ → IsCyclotomicExtension {p} F L →
    torsion_orbit_expression W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (finite_place_order w (algebraMap F L (jInv_1 W))) - 144 * finite_place_order w (p : L) ≤
        finite_place_order w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def weierstrass_height_condition_1 : Prop := valuation_point_condition → weierstrass_height_comparison_2 → weierstrass_local_condition_18

def weierstrass_global_condition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ → torsion_orbit_expression W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv_1 W))‖ ^ 3

def weierstrass_global_of_local_bounds : Prop :=
  weierstrass_character_condition_1 → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 → theta_coefficient_formula → residue_transform_condition → conjugate_entry_norm_bound →
    local_curve_bound_2 → discriminant_eisenstein_max_lower_bound → weierstrass_global_condition_4

def weierstrass_height_estimate_2 : Prop :=
  weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
    vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * torsion_coordinate_value κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x) →
    representation_sum_operator ρ (Finset.univ.filter (· ∈ H)) (period_coordinate_value κ τ) ≠ 0 → elliptic_prime_power_condition W p k

def weierstrass_height_of_local_bounds : Prop :=
  weierstrass_integrality_bound → weierstrass_log_height_condition → weierstrass_height_condition_1 → weierstrass_global_of_local_bounds → prime_level_expansion_condition →
    residue_transform_condition → conjugate_entry_norm_bound → local_curve_bound_2 → discriminant_eisenstein_max_lower_bound → weierstrass_height_estimate_2

end w_arith.Variants_1.is_surjective_mod_prime
