import P.ExistsDenominatorOfPolynomialRelation_M70909

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def witt_ghost_component (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def integral_model_variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    IntegralPolynomialModel.polynomial_coordinate_index K n ι :=
  (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem witt_coordinate_eq_frobenius_pow {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : witt_ghost_component p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
