import P.ExistsRingMapsWithNilpotentImages_M58304
import P.BinaryPolynomial_M45247
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open MvPolynomial

def projective_image_with_power_bounds : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ProjectiveImageCriterion S X (X ^ C) T ξ ev N
def integer_witness_or_projective_image : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ProjectiveImageCriterion S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def conjugate_product_condition : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → finite_place_sum T u X (2 ^ X) → finrank_adjoin_le_card_of_galois_labels T u ≤ X →
    ClosedProjectiveEmbedding q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    finite_place_sum T (abs_val_form_le T u ^ (2 * Λ.card) * block_diagonal_sum δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def polynomial_bound_condition_4 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (matrices_over_subring : IntermediateField (matrix_submodule T) L) (B : Finset (matrices_over_subring →ₐ[matrix_submodule T] L)),
    matrices_over_subring = IntermediateField.adjoin (matrix_submodule T) (Set.range x) → Module.finrank (matrix_submodule T) matrices_over_subring = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, finite_place_sum T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    FilteredValuationUnit T matrices_over_subring (T 0 * aeval T J) → Over (eval_int_mv_polynomial T) (X 0) O → IsSaturated_1 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : matrices_over_subring, ψ ≠ 0 ∧ finite_place_sum T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end SiegelGeometry.scalar_extension_condition_1
