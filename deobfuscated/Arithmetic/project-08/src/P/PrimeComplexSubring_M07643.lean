module
public import P.WeierstrassRepresentationSpace_M92196

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def zmod_two_by_two_matrix_condition {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ ∀ a : ZMod p, a ^ 2 + J.det ≠ 0

def weierstrass_reduction_condition_at_nat {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e J, torsion_basis_condition_1 W p e ∧ zmod_two_by_two_matrix_condition J ∧ ∀ σ, ∃ s : ℤˣ, ∀ a b,
    galois_action_on_points W σ (e a) = e b → galois_action_on_points W σ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)

def weierstrass_curve_condition_1 {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), is_period_pair (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def weierstrass_degree_bound_1 : ℕ := 2 ^ 2 ^ 160

def global_weierstrass_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    weierstrass_degree_bound_1 ≤ p → 2 * finrank ℚ F + 1 < p → weierstrass_reduction_condition_at_nat W p →
      ht (jInv_1 W) ≤ log p ^ 21 ∨
        logarithmicRadical_1 (jInv_1 W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv_1 W) + 50 * log p

def dedekind_elliptic_condition : Prop :=
  ∀ (d : ℕ) (A : ℝ), EtaleSolution d (1 / 50) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → weierstrass_degree_bound_1 ≤ p → 2 * d + 1 < p →
      weierstrass_reduction_condition_at_nat W p → ht (jInv_1 W) ≤ log p ^ 21 + 50 * |A| * (1 + log |(discr F : ℝ)|)

def weierstrass_conductor_bound (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W →
    p.Prime → weierstrass_reduction_condition_at_nat W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv_1 W)) ^ γ

def weierstrass_prime_bound_of_discriminant : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), weierstrass_conductor_bound c γ → EtaleSolution d (1 / 50) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → weierstrass_curve_condition_1 W → p.Prime → weierstrass_reduction_condition_at_nat W p →
        (p : ℝ) ≤ weierstrass_degree_bound_1 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def modular_weight_condition_1 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) : Prop :=
  (∀ v, κ v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0) ∧
  (∀ v w, κ (v + 24 • w) = κ v) ∧ ∀ t : ℤ, IsCoprime t 6 → ∃ c : ℂ, ∀ x : Fin 3 → ℤ,
    ∑ y : Fin 3 → Fin 24, (κ fun i => (y i : ℕ)) *
      Complex.exp (-2 * π * Complex.I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * κ x

def torsion_bound_condition_1 (p n s k : ℕ) : Prop :=
  (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p ∧
    (p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10)

variable {p : ℕ} [Fact p.Prime]

noncomputable def period_coordinate_value (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑' v : Fin 3 → ℤ, if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

noncomputable def torsion_coordinate_value (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  period_coordinate_value κ τ x * ModularForm.eta τ ^ s

noncomputable def residue_character_1 (t : ZMod p) : ℂ := ZMod.stdAddChar ((48 : ZMod p)⁻¹ * t)

noncomputable def prime_complex_subring (p : ℕ) [Fact p.Prime] : Subring ℂ :=
  Subring.closure {(ZMod.stdAddChar (1 : ZMod p) : ℂ)}

def representation_condition (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) : Prop :=
  (∀ g, ρ g * (ρ g)ᴴ = 1) ∧ (∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ prime_complex_subring p) ∧
  (∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∃ c : ℂ, ∀ x y,
    ρ g x y = c * residue_character_1 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)) ∧
  ∀ g : SL(2, ZMod p), g 1 0 = 0 → ∃ c : ℂ, (g 0 0 = 1 → c = 1) ∧ ∀ x y,
    ρ g x y = if y = g 0 0 * x then c * residue_character_1 (g 0 0 * g 0 1 * x ^ 2) else 0

noncomputable def tensor_action_1 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : ℂ := ∑ y : Fin 3 → ZMod p, (∏ i, ρ g (x i) (y i)) * φ y

noncomputable def special_linear_fiber (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset SL(2, ZMod p) :=
  Finset.univ.filter fun g => g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)

noncomputable def representation_transform (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ special_linear_fiber J, tensor_action_1 ρ g φ

def vojta_estimate_condition (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) : Prop :=
  μ ≠ 0 ∧ c₄ = μ ^ 4 * ModularForm.E₄ τ ∧ c₆ = μ ^ 6 * ModularForm.E₆ τ

end Corollaries_1
