module
public import P.SquareCornerBounds_M12944

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.EffectiveForm_1
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def derivation_frame_condition (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  valuation_exponent_bound r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.ArithmeticScaleConditions a' X L 6 ∧ 𝒢.ScaleSeparationBounds a X L ξ ∧ 𝒢.derivation_family_bound X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.EquivariantDomainMap X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ der_108 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.exists_complementary_rank_minor u y).row ∧ bounded_algebraic_relation_1 a y (ξ ∘ I) ξ

def coordinate_derivation_condition_1 (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : ValuationUnitChart O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded_1 b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.SquareCornerBounds D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.SquareCornerBounds (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def derivation_family_condition_1 (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.exists_complementary_rank_minor u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.exists_complementary_rank_minor v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.exists_complementary_rank_minor u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def valued_derivation_condition_2 (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.exists_complementary_rank_minor u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.exists_complementary_rank_minor v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.exists_complementary_rank_minor u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def absolute_value_condition_75 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.derivation_frame_condition a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, Bounded_1 (valuation_exponent_bound r a) (τ l)) ∧ 𝒢.ScaleSeparationBounds (2 * valuation_exponent_bound r a) X (L + submodule_dimension_bound_of_span a' 1) f ∧
        LinearIndependent F (𝒢.exists_complementary_rank_minor u f).row ∧ 𝒢.coordinate_derivation_condition_1 (valuation_exponent_bound r a) y (ξ ∘ I) ξ v f

def valuation_comparison_condition_36 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.derivation_frame_condition a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded_1 (valuation_exponent_bound r a) (τ l)) → 𝒢.ScaleSeparationBounds (2 * valuation_exponent_bound r a) X (L + submodule_dimension_bound_of_span a' 1) f →
    LinearIndependent F (𝒢.exists_complementary_rank_minor u f).row → 𝒢.coordinate_derivation_condition_1 (valuation_exponent_bound r a) y (ξ ∘ I) ξ v f →
      𝒢.derivation_family_condition_1 a' (X ^ size (L + submodule_dimension_bound_of_span a' 6)) ξ f v u

def local_bound_condition_3 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.derivation_frame_condition a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, Bounded_1 (valuation_exponent_bound r a) (τ l)) → 𝒢.ScaleSeparationBounds (2 * valuation_exponent_bound r a) X (L + submodule_dimension_bound_of_span a' 1) f →
    LinearIndependent F (𝒢.exists_complementary_rank_minor u f).row → 𝒢.coordinate_derivation_condition_1 (valuation_exponent_bound r a) y (ξ ∘ I) ξ v f →
      𝒢.valued_derivation_condition_2 a' ξ f v u

def absolute_value_condition_31 : Prop := bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations → exists_derivation_adjustment_for_square_bounds → absolute_value_condition_75
def valuation_growth_condition_12 : Prop := bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure → valuation_comparison_hypothesis → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations →
  integral_element_absolute_value_bound → resultant_valuation_condition_1 → valuation_comparison_condition_36
def absolute_value_valuation_condition_16 : Prop := bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure → valuation_comparison_hypothesis → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations →
  resultant_valuation_condition_1 → local_bound_condition_3
def valuation_extension_condition_160 : Prop := absolute_value_condition_75 → valuation_comparison_condition_36 → local_bound_condition_3 → exists_independent_minor_and_residue_lifts

end w_arith.V.number_field_polynomial_2
