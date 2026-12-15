module

public import P.LiftMatrixTupleSubspace_M57892
public import P.PolynomialTupleMemCongr_M08672

@[expose] public section

noncomputable section
namespace com_125
namespace PolynomialLinearAlgebra
open Ari_102 Polynomial

section colored_interpolation_condition
variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (e : ℕ)

def integral_coordinate_pair (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.exists_factorial_unit_threshold_of_std v a 0, E.exists_factorial_unit_threshold_of_std v a 1)

def rational_coordinate_pair (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def coordinate_degree (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def indexed_sum_kernel {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  polynomial_of_pair (q p.1 0) ^ (p.2 : ℕ) * polynomial_of_pair (q p.1 1) ^ (coordinate_degree s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, polynomial_of_pair (q u 0) ^ (3 * s u)

def block_index_matrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, polynomial_of_pair (integral_coordinate_pair E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (indexed_sum_kernel s e (integral_coordinate_pair E) p).coeff r) c

variable {s e}

theorem exponent_sum_erase (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (coordinate_degree s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold coordinate_degree
  omega

theorem nat_degree_indexed_sum_kernel_le {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (indexed_sum_kernel s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← exponent_sum_erase he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (nat_degree_linear_pow_le _ _) (nat_degree_linear_pow_le _ _))) (nat_degree_prod_linear_pow_le _ _ _))

theorem reflect_indexed_sum_kernel {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (indexed_sum_kernel s e q p) = indexed_sum_kernel s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← exponent_sum_erase he p, indexed_sum_kernel, indexed_sum_kernel, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (nat_degree_linear_pow_le _ _) (nat_degree_linear_pow_le _ _))) (nat_degree_prod_linear_pow_le _ _ _),
    reflect_mul _ _ (nat_degree_linear_pow_le _ _) (nat_degree_linear_pow_le _ _), reflect_pair_pow,
    reflect_pair_pow, swap_prod_polynomial_of_pair]

variable (s e)

theorem map_polynomial_pair (v : Fin k) (a : Fin 2) :
    (polynomial_of_pair (integral_coordinate_pair E v a)).map (Int.castRingHom ℚ) = polynomial_of_pair (rational_coordinate_pair E v a) := by
  simp [polynomial_of_pair, integral_coordinate_pair, rational_coordinate_pair, E.cast v, cast_int_matrix]

theorem lift_polynomial_eq_prod : lift_polynomial_2 E s = ∏ v, polynomial_of_pair (rational_coordinate_pair E v 0) ^ s v := rfl

theorem lift_coefficient_matrix_entry (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    cast_int_matrix ℚ (block_index_matrix E s e) r (Sum.inl j) = weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, polynomial_of_pair (integral_coordinate_pair E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      lift_polynomial_2 E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, map_polynomial_pair, lift_polynomial_eq_prod]
  simp only [cast_int_matrix, Matrix.map_apply, block_index_matrix, Sum.elim_inl, weighted_atlas_transform.rectangular_polynomial_matrix]
  rw [← h, coeff_map]
  simp

theorem right_entry_eq_kernel_coeff (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    cast_int_matrix ℚ (block_index_matrix E s e) r (Sum.inr p) = (indexed_sum_kernel s e (rational_coordinate_pair E) p).coeff r := by
  have h : (indexed_sum_kernel s e (integral_coordinate_pair E) p).map (Int.castRingHom ℚ) = indexed_sum_kernel s e (rational_coordinate_pair E) p := by
    simp [indexed_sum_kernel, Polynomial.map_prod, map_polynomial_pair]
  simp only [cast_int_matrix, Matrix.map_apply, block_index_matrix, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem indexed_kernel_sum_expansion (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_index_matrix E s e)) x =
      arithmeticAction_1 A.M.W (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, polynomial_vector_tuple (e + ∑ v, s v) (indexed_sum_kernel s e (rational_coordinate_pair E) p) (x (Sum.inr p)) := by
  funext r
  simp only [binary_map_apply_eq_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, polynomial_vector_tuple, lift_coefficient_matrix_entry,
    right_entry_eq_kernel_coeff]

end colored_interpolation_condition

end PolynomialLinearAlgebra

end com_125
