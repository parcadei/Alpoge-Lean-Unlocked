import P.WittMatrixEntry_M92893
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def shifted_entry_index (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (k : Fin N) (b : Fin (N - 1)) : polynomial_entry_index N q d (kappa5_1 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def witt_integer (M : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) := Ring.inverse ((M : WittVector p
    (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ kappa5_1 N t)

def indexed_witt_lift_3 (M : ℤ) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) → WittVector p
    (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin (N + 1)) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) ×
      Fin d => kappa10_1 N q t + 1))
    (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.u g, i)) fun k =>
    ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) ×
        Fin d => kappa10_1 N q t + 1)
      (witt_integer p N t M * a b) * exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_index_family_1.y' g k b, i)

def matrix_witt_coordinate_lift (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) :=
  WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => kappa10_1 N q t + 1) (indexed_witt_lift_3 p N q d t M i g
      a)).toRingHom
    (WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => kappa10_1 N q t + 1)
        (witt_monomial_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (kappa10_1 N q t) N (witt_matrix_image p N q d σ B i g.1)))

def witt_coordinate_lift_of_maps (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_entry_index N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_entry_index N q d
      (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
      (witt_matrix_image p N q d σ B i g.1 j k * witt_integer p N t M) *
    ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_entry_index N q d (kappa5_1 N t)
        × Fin d => kappa10_1 N q t + 1)
      (a b) * exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (shifted_entry_index N q d t g k b, i)

def witt_matrix_term (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t))
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_index_family_1 N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1) :=
  WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : polynomial_entry_index N q d (kappa5_1 N t) × Fin d => kappa10_1 N q t + 1)
      (witt_matrix_entry p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (kappa10_1 N q t + 1))).toRingHom
    (witt_coordinate_lift_of_maps p N q d t σ B M i g a)
end

end ExplicitBounds_1.EffectiveSubspace_1
