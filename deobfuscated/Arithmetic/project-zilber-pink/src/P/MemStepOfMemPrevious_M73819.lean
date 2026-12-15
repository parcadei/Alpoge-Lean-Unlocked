module

public import P.CoordinateAtInfinityNeZero_M93835
public import P.WeightedLatticeFiltration_M87319

@[expose] public section

noncomputable section
namespace com_125
namespace PolynomialLinearAlgebra
open Ari_102 Polynomial

section labelled_configuration_relation
variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}

theorem mem_step_of_mem_previous (hW : WeightedLatticeFiltration E s W) (n : ℤ) (w : Fin k) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := int_102.Sub.le_iff_pointwise.1 h hy
  simpa using this

theorem step_mem_previous_subspace (hW : WeightedLatticeFiltration E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := mem_step_of_le (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact int_102.Sub.le_iff_pointwise.1 (hW.ge p.1 n) h1

theorem polynomial_tuple_coordinate_bound (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    polynomial_vector_tuple (e + ∑ v, s v) (indexed_sum_kernel s e (rational_coordinate_pair E) p) y ∈ (unimodular_coordinate_submodule E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := exponent_sum_erase he p
  have exists_normalized_moment_derivative : (1 : ℚ[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := unit_tuple_mem_coordinate_submodule E w hy'
    have h1 := tuple_mul_prod_pair_pow E w exists_normalized_moment_derivative h0 (Finset.univ.erase w) (fun u => rational_coordinate_pair E u 0) (fun u => 3 * s u)
    have has_deriv_at_linear_mul_difference : ((∏ u ∈ Finset.univ.erase w, polynomial_of_pair (rational_coordinate_pair E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (nat_degree_prod_linear_pow_le _ _ _).trans_lt (by omega)
    have h2 := linear_pow_mul_tuple_mem E w has_deriv_at_linear_mul_difference h1 (rational_coordinate_pair E w 1) (coordinate_degree s e w - i)
    have hlo_173 : (polynomial_of_pair (rational_coordinate_pair E w 1) ^ (coordinate_degree s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, polynomial_of_pair (rational_coordinate_pair E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (coordinate_degree s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (nat_degree_linear_pow_le _ _)
        (nat_degree_prod_linear_pow_le _ _ _) |>.trans_lt (by omega))
    have h3 := pair_pow_mul_mem_coordinate_submodule E w hlo_173 h2 i
    have hQ : polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (polynomial_of_pair (rational_coordinate_pair E w 1) ^ (coordinate_degree s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, polynomial_of_pair (rational_coordinate_pair E u 0) ^ (3 * s u)) * 1)) = indexed_sum_kernel s e (rational_coordinate_pair E) ⟨w, i⟩ := by
      simp only [indexed_sum_kernel, rational_coordinate_pair, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (polynomial_tuple_mem_congr E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := mem_step_of_mem_previous E hW n w (step_mem_previous_subspace E hW n ⟨v, i⟩ hy)
    have h0 := unit_tuple_mem_coordinate_submodule E w hy'
    have h1 := tuple_mul_prod_pair_pow E w exists_normalized_moment_derivative h0 ((Finset.univ.erase v).erase w) (fun u => rational_coordinate_pair E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, polynomial_of_pair (rational_coordinate_pair E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (nat_degree_prod_linear_pow_le _ _ _).trans_lt (by omega)
    have h2 := linear_pow_mul_tuple_mem E w hdP h1 (rational_coordinate_pair E v 1) (coordinate_degree s e v - i)
    have hlo_173 : (polynomial_of_pair (rational_coordinate_pair E v 1) ^ (coordinate_degree s e v - i) * P).natDegree < 1 + T + (coordinate_degree s e v - i) :=
      natDegree_mul_le.trans_lt (by have := nat_degree_linear_pow_le (rational_coordinate_pair E v 1) (coordinate_degree s e v - i); omega)
    have h3 := linear_pow_mul_tuple_mem E w hlo_173 h2 (rational_coordinate_pair E v 0) i
    have h_loc_19758 : (polynomial_of_pair (rational_coordinate_pair E v 0) ^ (i : ℕ) * (polynomial_of_pair (rational_coordinate_pair E v 1) ^ (coordinate_degree s e v - i) * P)).natDegree <
        1 + T + (coordinate_degree s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := nat_degree_linear_pow_le (rational_coordinate_pair E v 0) i; omega)
    have h4 := pair_pow_mul_mem_coordinate_submodule E w h_loc_19758 h3 (3 * s w)
    have hQ : polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (polynomial_of_pair (rational_coordinate_pair E v 0) ^ (i : ℕ) *
        (polynomial_of_pair (rational_coordinate_pair E v 1) ^ (coordinate_degree s e v - i) * P)) = indexed_sum_kernel s e (rational_coordinate_pair E) ⟨v, i⟩ := by
      rw [hP, indexed_sum_kernel, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => polynomial_of_pair (rational_coordinate_pair E u 0) ^ (3 * s u)) hwv]
      simp only [rational_coordinate_pair]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (polynomial_tuple_mem_congr E w (by simp only at hsum; omega)).1 h4

theorem tuple_step_sum_formula (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (block_index_matrix E s e) (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n e)
      (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_sum_index_submodule_iff] at hx
  rw [int_102.Sub.mem_matrix_preimage_iff, indexed_kernel_sum_expansion]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← lift_matrix_tuple_subspace E s n e] at h1
    exact int_102.Sub.le_iff_pointwise.1 (iInf_le (fun v => unimodular_coordinate_submodule E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (int_102.Sub.mem_matrix_preimage_iff.1 h1)
  · exact polynomial_tuple_coordinate_bound E hW n he p ((weighted_atlas_transform.mem_coordinate_product_iff _ _).1 hx.2 p) w

end labelled_configuration_relation

end PolynomialLinearAlgebra

end com_125
