module
public import P.PrimeComplexSubring_M07643

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def selected_levels_weight_existence : Prop := ∀ n : ℕ, n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ∃ κ, modular_weight_condition_1 n κ

def local_number_field_valuation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∃ ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ, representation_condition ρ

def weierstrass_character_condition_1 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p), ((fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ) τ =
        tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (torsion_coordinate_value κ s τ) x) ∧
      ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
        HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (torsion_coordinate_value κ s τ x) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (period_coordinate_value κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
        b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def elliptic_local_condition_2 : Prop :=
  ∀ (A : Subring ℂ) (m a : ℕ) (g : ModularForm 𝒮ℒ (12 * m : ℕ)), (∀ i, (qExpansion 1 g).coeff i ∈ A) →
    (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧ (∀ i < a, c i = 0) ∧
      c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧ ∀ τ, g τ =
        ∑ i ∈ Finset.range (m + 1), c i * ModularForm.discriminant τ ^ i * ModularForm.E₄ τ ^ (3 * (m - i))

def valuation_point_condition : Prop :=
  ∀ (N m : ℕ) (g : ModularForm (Gamma N) (12 * m : ℕ)) (L : Subfield ℂ) (v : AbsoluteValue L ℝ) (τ : ℍ)
    (μ : ℂ) (c D : L), 1 ≤ N → IsNonarchimedean v → μ ≠ 0 → (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 →
    (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ →
    (∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1) →
      (∀ y : L, (y : ℂ) = μ ^ (12 * m) * g τ → v y ≤ max (v c) (v D) ^ m) ∧
      (v D < v c → (∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
        (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
        ∀ i < r, (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0) → g τ ≠ 0)

def nonarchimedean_modular_form_bound : Prop := elliptic_local_condition_2 → valuation_point_condition

def modular_form_conjugation_condition : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ (c₄ c₆ : ℂ) (τ τ' : ℍ) (μ μ' : ℂ), vojta_estimate_condition c₄ c₆ τ μ → vojta_estimate_condition (σ c₄) (σ c₆) τ' μ' →
      ∃ γ : SL(2, ℤ), ∀ i, σ (μ ^ k i * g i τ) = μ' ^ k i * ((g (u i) : ℍ → ℂ) ∣[(k i : ℤ)] γ) τ'

def elliptic_reduction_condition_2 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∃ g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k,
    (∀ a τ, (2 * π * Complex.I) ^ k * g a τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) ∧
    ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (g a)).coeff m) = (qExpansion p (g ![a 0, t * a 1])).coeff m

def weierstrass_reduction_hypothesis_3 : Prop :=
  ∀ c₄ c₆ : ℂ, c₄ ^ 3 ≠ c₆ ^ 2 → ∃ τ μ, τ ∈ ModularGroup.fd ∧ vojta_estimate_condition c₄ c₆ τ μ ∧
    ‖μ‖ ^ 12 ≤ 10 ^ 10 * max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) ∧
    log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) ≤ 7 * τ.im + 100

def elliptic_reduction_condition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), torsion_basis_condition_1 W p e ∧ (∀ x, ι (f x) = μ ^ k * torsion_coordinate_value κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galois_action_on_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x

def dedekind_weierstrass_condition_14 : Prop :=
  modular_form_conjugation_condition → elliptic_reduction_condition_2 → weierstrass_character_condition_1 → serre_uniformity_question_1 → torsion_basis_product_formula → elliptic_reduction_condition_5

def dedekind_weierstrass_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (s : Finset (ZMod p × ZMod p))
    (c : ZMod p × ZMod p → K), ψ ≠ 1 → (s.card + 1) ^ 2 ^ s.card < p →
    (∀ t : ZMod p, ∑ z ∈ s, c z * ψ (z.1 * t ^ 2 + z.2 * t) = 0) → ∀ z ∈ s, c z = 0

def modular_discriminant_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → weierstrass_degree_bound_1 ≤ p →
    zmod_two_by_two_matrix_condition J → s ⊆ special_linear_fiber J → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 200 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def modular_period_condition : Prop := dedekind_weierstrass_condition → modular_discriminant_condition

def curve_valuation_principle : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → zmod_two_by_two_matrix_condition J →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → representation_transform ρ J (period_coordinate_value κ τ) ≠ 0

def torsion_reduction_condition : Prop := modular_discriminant_condition → weierstrass_character_condition_1 → valuation_point_condition → curve_valuation_principle

def modular_torsion_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    weierstrass_reduction_condition_at_nat W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F)

def integral_weierstrass_model : Prop :=
  serre_uniformity_4 → serre_uniformity_statement → torsion_basis_product_formula → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition →
    weierstrass_reduction_hypothesis_3 → modular_torsion_condition

def elliptic_extension_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    Q.Anisotropic → 1 ≤ A → A ≤ B → 4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

noncomputable def modular_residue_value {p : ℕ} (c : ZMod 48) (τ : ℍ) (x : ZMod p) : ℂ :=
  ∑' m : ℤ, if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0

noncomputable def character_sum {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * residue_character_1 (-(2 * x + a) * b)

def weierstrass_uniformity_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 5 ≤ p → representation_condition ρ →
    ∀ (g : SL(2, ZMod p)) (φ φ' : ZMod p → ℂ), p * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 ≤ ∑ v : Fin 2 → ZMod p,
      ‖character_sum φ (v 1) (v 0)‖ * ‖character_sum φ' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖

def weierstrass_reduction_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), weierstrass_degree_bound_1 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖modular_residue_value c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2 ∧
    (τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖character_sum (modular_residue_value c τ) a b‖ ≤ (∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im))

def period_representation_transform_ne_zero : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ), weierstrass_degree_bound_1 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → modular_weight_condition_1 n κ → representation_condition ρ → ρ (-1) * ρ (-1) = 1 →
    tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ → zmod_two_by_two_matrix_condition J → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → representation_transform ρ J (period_coordinate_value κ τ) ≠ 0

def weierstrass_dedekind_criterion : Prop := elliptic_extension_condition_1 → weierstrass_uniformity_condition → weierstrass_reduction_condition → period_representation_transform_ne_zero

def elliptic_prime_power_condition {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (y : L),
    IsCyclotomicExtension {p} F L ∧ y ≠ 0 ∧
    (∀ w : HeightOneSpectrum (𝓞 L), 3 * min 0 (finite_place_order w (algebraMap F L (jInv_1 W))) -
      144 * finite_place_order w (p : L) ≤ finite_place_order w (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))) ∧
    ∀ σ : L →+* ℂ, ‖σ (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
      (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv_1 W))‖ ^ 3

def weierstrass_reduction_condition_30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    weierstrass_degree_bound_1 ≤ p → 2 * finrank ℚ F + 1 < p → weierstrass_reduction_condition_at_nat W p →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ elliptic_prime_power_condition W p (if p % 3 = 2 then 2 else 10)

def weierstrass_reduction_of_modular_torsion : Prop :=
  selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 →
    elliptic_reduction_condition_5 → curve_valuation_principle → modular_torsion_condition → period_representation_transform_ne_zero → weierstrass_reduction_condition_30

def j_height_and_discriminant_order_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    weierstrass_reduction_condition_at_nat W p → arithmetic_height (jInv_1 W) ≤ 1 / p * ht (jInv_1 W) + log p ∧
      (p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (6 * p : F) = 1 →
        0 ≤ finite_place_order w (jInv_1 W) → 3 ∣ finite_place_order w W.Δ)

def torsion_orbit_condition : Prop :=
  serre_uniformity_question_3 → torsion_basis_product_formula → serre_uniformity_statement → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition →
    weierstrass_reduction_hypothesis_3 → j_height_and_discriminant_order_condition

def global_weierstrass_of_local_discriminant : Prop := weierstrass_reduction_condition_30 → j_height_and_discriminant_order_condition → global_weierstrass_condition

def modular_form_estimates : Prop := global_weierstrass_condition → dedekind_elliptic_condition ∧ weierstrass_prime_bound_of_discriminant

end Corollaries_1
