module
public import P.ThetaCoefficientFormula_M41154
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def residue_triple_sum (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def special_linear_subset_condition (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) : Prop :=
  R ⊆ special_linear_fiber J ∧ (∀ g ∈ special_linear_fiber J, g ∈ R ∨ -g ∈ R) ∧ ∀ g ∈ R, -g ∉ R

noncomputable def finite_fourier_transform (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (R : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ R, tensor_action_1 ρ g φ

def exists_integral_entry_lifts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ), 5 ≤ p → representation_condition ρ → IsNonarchimedean v →
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      ∀ g x y, ∃ a : L, (a : ℂ) = ρ g x y ∧ v a ≤ 1 ∧ (ρ g x y ≠ 0 → v a = 1)

def number_field_local_condition_6 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (L : Subfield ℂ) (v : AbsoluteValue L ℝ), weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → special_linear_subset_condition J R →
    IsNonarchimedean v → (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      (∀ x, ∃ a : L, (a : ℂ) = tensor_action_1 ρ h (finite_fourier_transform ρ R (residue_triple_sum n κ)) x ∧ v a ≤ 1) ∧
        ∃ x, ∃ a : L, (a : ℂ) = tensor_action_1 ρ h (finite_fourier_transform ρ R (residue_triple_sum n κ)) x ∧ v a = 1

def number_field_integer_ideal_condition : Prop := prime_residue_matrix_condition_2 → exists_integral_entry_lifts → number_field_local_condition_6

def PadicClosureEmbedding : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (w : HeightOneSpectrum (𝓞 F))
    (p M : ℕ) [Fact p.Prime], w.valuation F (p : F) = 1 → 1 < w.valuation F j →
    ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧ (∀ x, φ x ∈ L) ∧
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L ∧ (∀ a : L, (a : ℂ) = φ j → 1 < v a) ∧
      (∀ a : L, (a : ℂ) = p → v a = 1) ∧ ∃ S : Finset L, M < S.card ∧
        ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1

def exists_simultaneous_unit_pairings : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (X : Type) [Fintype X] (U : Finset (X → L)),
    IsNonarchimedean v → (∀ u ∈ U, ∀ x, v (u x) ≤ 1) → (∀ u ∈ U, ∃ x, v (u x) = 1) →
    (∃ S : Finset L, U.card * Fintype.card X < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1) →
      ∃ l : X → L, (∀ x, v (l x) ≤ 1) ∧ ∀ u ∈ U, v (∑ x, l x * u x) = 1

def curve_valuation_of_padic_embedding_and_bounds : Prop :=
  weierstrass_character_condition_1 → theta_coefficient_formula → valuation_point_condition → number_field_local_condition_6 → PadicClosureEmbedding → exists_simultaneous_unit_pairings →
    curve_valuation_principle

end w_arith.Variants_1.is_surjective_mod_prime
