import P.ShiftedEntryEqDiagonalEntry_M23768

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def polynomial_matrix_index (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : polynomial_block_index_type N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def integer_witt_vector (M : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) :=
  Ring.inverse ((M : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ lie_representation_prod N q t)

def indexed_witt_lift (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d =>
        packing_count N q t + 1)
      (integer_witt_vector p N q t M * a b) * exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y' g k b, i)

def matrix_family_witt_coordinate_lift (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) :=
  WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) fun k =>
      exists_universal_support_polynomial p (fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.u g k, i) ^ lie_representation_prod N q t *
        indexed_witt_lift p N q d t M i g a k).toRingHom
    (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N (map_matrix_witt p N q d σ B i g))

def twisted_witt_lift (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ :
      polynomial_block_index_type N q d × Fin d => packing_count N q t + 1)
      (map_matrix_witt p N q d σ B i g j k * integer_witt_vector p N q t M) *
    ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_block_index_type N q d × Fin d =>
        packing_count N q t + 1)
      (a b) * exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_matrix_index N q d g k b, i)

def witt_tail (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin N) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1) :=
  WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1)
      (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))).toRingHom
    (twisted_witt_lift p N q d t σ B M i g a)
end

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
