import Mathlib

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open MvPolynomial

def ClosedProjectiveEmbedding {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, ClosedProjectiveEmbedding f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def mem_valuation_subring_of_over (T : σ → L) : Subring L := IC (Set.range T)
def divisor_section_space_1 (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def eval_int_mv_polynomial (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def GradedFractionGenerators (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def finite_place_sum (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ mem_valuation_subring_of_over T ∧ GradedFractionGenerators (divisor_section_space_1 T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def block_diagonal_sum (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev matrix_submodule (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def finrank_adjoin_le_card_of_galois_labels (T : σ → L) (a : L) : ℕ := (minpoly (matrix_submodule T) a).natDegree
def abs_val_form_le (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (matrix_submodule T) a))
structure ProjectiveImageCriterion {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, finite_place_sum T (N * ξ i) X (2 ^ X)
  eval_eq_quadratic_remainder : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def FilteredValuationUnit (T : σ → L) (matrices_over_subring : IntermediateField (matrix_submodule T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : matrices_over_subring →ₐ[matrix_submodule T] L, ι ≠ ι' → ∃ b : matrices_over_subring, (b : L) ∈ divisor_section_space_1 T ∧ O.valuation (ι b - ι' b) = 1
def IsSaturated_1 {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end SiegelGeometry.scalar_extension_condition_1
