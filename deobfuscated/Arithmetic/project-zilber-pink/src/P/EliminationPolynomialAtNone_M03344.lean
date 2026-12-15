module
public import P.HeightTransfer_M95839

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

def sum_option_reassoc {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def elimination_polynomial_at_none : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, Bounded_1 g (Y i)) →
  (∃ t : ℕ, t ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g ∧ w_arith.IntegralPolynomialCoordinates.mv_polynomial_family_specialization (fun i => rename sum_option_reassoc (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g ∧
      (∀ k, Bounded_1 (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def polynomial_relation_of_specialization_invariance : Prop := w_arith.IntegralPolynomialCoordinates.specialization_invariance → elimination_polynomial_at_none

def bounded_polynomial_relations_after_specialization : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded_1 g (Y i)) →
  w_arith.IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g ∧
        (∀ k, Bounded_1 (w_arith.IntegralPolynomialCoordinates.integrality_degree_bound_2 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def arithmetic_bound_of_polynomial_relation : Prop := elimination_polynomial_at_none → bounded_polynomial_relations_after_specialization

def number_field_vanishing_condition : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, Bounded_1 B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def polynomial_relation_of_bound_and_vanishing : Prop := bounded_polynomial_relations_after_specialization → number_field_vanishing_condition → w_arith.IntegralPolynomialCoordinates.reduction_polynomial_relation_condition

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.IntegralPolynomialCoordinates
