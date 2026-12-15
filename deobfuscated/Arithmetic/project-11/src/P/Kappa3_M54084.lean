import P.BlockMemLieAlgebraIff_M45749
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

def kappa3_1 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def number_field_degree_constant (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (kappa3_1 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def eval_auxiliary_family {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index j i))

def fueter_polya_conjecture_6 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (number_field_degree_constant F d)

def fueter_polya_conjecture : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (number_field_degree_constant F d)

def fueter_polya_degree_condition : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (number_field_degree_constant F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def packing_density_condition : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, translated_modular_norm.lie_hom_of_commutator (A g) ≤ ((d : ℝ) + 2) * ∑ g', translated_modular_norm.lie_hom_of_commutator (V g') + w_arith.derivation_finset_prod x + ((Fintype.card ι : ℝ) +
          1) * number_field_degree_constant F d

def packing_polynomial_condition_3 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, eval_auxiliary_family y j = μ * ξ j

def fueter_polya_condition_1 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affineHeight_1 ξ ≤ ((N : ℝ) - 1) * affineHeight_1 (![ξ j₁, ξ j₂] : Fin 2 → F)

def binary_packing_condition : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (sec_103 : ℕ), sec_103 ≤ d ∧ M₀ ≠ 0 ∧ w_arith.derivation_finset_prod M₀ ≤ number_field_degree_constant F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (sec_103 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], translated_modular_norm.lie_hom_of_commutator x ≤ affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + number_field_degree_constant F d) ∧
      translated_modular_norm.lie_hom_of_commutator g ≤ max (translated_modular_norm.lie_hom_of_commutator ξ₁) (translated_modular_norm.lie_hom_of_commutator ξ₂) + number_field_degree_constant F d ∧
      (d : ℝ) * affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - number_field_degree_constant F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def norm_and_infinite_place_log_bounds : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ (d : ℝ) * translated_modular_norm.lie_hom_of_commutator x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator x) ≤ Real.log (w (x : F)))

end ExplicitBounds_1.EffectiveSubspace_1
