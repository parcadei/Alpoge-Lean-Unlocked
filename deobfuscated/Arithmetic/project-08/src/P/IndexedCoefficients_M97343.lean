module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial

abbrev coefficient_index_type (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def indexed_coefficients {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def polynomial_index_relation {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (coefficient_index_type n)) (f : coefficient_index_type n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev prime_local_ring {n : ℕ} (℘ : Ideal (coefficient_index_type n)) [℘.IsPrime] : Type := FractionRing (coefficient_index_type n ⧸ ℘)

def prime_local_polynomial {n : ℕ} (℘ : Ideal (coefficient_index_type n)) [℘.IsPrime] : (prime_local_ring ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (coefficient_index_type n ⧸ ℘) (prime_local_ring ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end w_arith.tower_pairing_criterion
