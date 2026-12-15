module
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def torsion_period_value (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def period_invariants_eq_scaled_eisenstein : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def normalized_product_eq_torsion_value : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → vojta_estimate_condition W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (torsion_period_value L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W (X k)) ^ 2 / W.Δ ^ (p - 1) = torsion_value τ a

def weierstrass_discriminant_condition : Prop := weierstrass_representation_uniformity_condition → period_invariants_eq_scaled_eisenstein → normalized_product_eq_torsion_value

def weierstrass_local_order_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, torsion_basis_condition_1 W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (torsion_period_value L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (torsion_period_value L p a) ≠ 0

def elliptic_discriminant_condition_2 : Prop := torsion_basis_product_formula → serre_uniformity_question_1 → period_invariants_eq_scaled_eisenstein → weierstrass_local_order_condition

def weierstrass_local_norm_condition : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def weierstrass_local_integrality_condition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def elliptic_invariant_condition : Prop := weierstrass_local_norm_condition → weierstrass_local_integrality_condition

def theta_coefficient_formula : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = torsion_coordinate_value κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def prime_level_expansion_condition : Prop := weierstrass_character_condition_1 → theta_coefficient_formula

def weierstrass_reduction_hypothesis_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (h_arg_10700 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * h_arg_10700 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (h_arg_10700 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        h_arg_10700 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (torsion_period_value L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (torsion_period_value L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * h_arg_10700 a τ)

def local_base_change_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), torsion_basis_condition_1 W p e ∧ (∀ x, ι (f x) = μ ^ k * torsion_coordinate_value κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galois_action_on_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (torsion_period_value L p a) - ι (algebraMap F _ W.b₂) / 12

def elliptic_isogeny_condition : Prop :=
  modular_form_conjugation_condition → elliptic_reduction_condition_2 → weierstrass_character_condition_1 → theta_coefficient_formula → weierstrass_local_order_condition →
    weierstrass_local_norm_condition → weierstrass_local_integrality_condition → weierstrass_reduction_hypothesis_2 → local_base_change_condition

def weierstrass_integrality_condition_17 : Prop :=
  modular_form_conjugation_condition → elliptic_reduction_condition_2 → weierstrass_character_condition_1 → serre_uniformity_question_1 → torsion_basis_product_formula → local_base_change_condition

def weierstrass_reduction_condition_28 : Prop :=
  local_base_change_condition → normalized_product_eq_torsion_value → local_weierstrass_condition_3

def dedekind_model_condition_1 : Prop := local_base_change_condition → elliptic_reduction_condition_5

def weierstrass_local_hypothesis : Prop :=
  weierstrass_integrality_condition_17 → weierstrass_discriminant_condition → period_invariants_eq_scaled_eisenstein → weierstrass_reduction_condition_28 →
    weierstrass_local_estimate

end Corollaries_1
