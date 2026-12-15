module

public import P.ObservableFiltrationHypotheses_M24916
import P.PowUnit_M60539

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixEstimates
open weighted_atlas_transform int_102.Sub
variable {k : ℕ}

def matrix_norm_scaling_smul (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => rectangular_polynomial_matrix (X ^ (p.2 : ℕ)) e e' r p.1

def matrix_product_polynomial_1 (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, matrix_row_polynomial (exists_factorial_unit_threshold_of_std v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem weighted_product_matrix_apply {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((int_102.Sub.wei_100 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (reindex_matrix K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, reindex_matrix]
  refine le_antisymm (int_102.Sub.map_le_iff_le_comap_2.2 ?_) (iSup_le fun j => ?_)
  · rw [coordinate_inf_eq]
    refine inf_matrix_bounds_le _ _ (reindex_transpose_mul_self K ι J) fun j => int_102.Sub.map_le_iff_le_comap_2.1 ?_
    rw [int_102.Sub.ring_map_comp_compatible, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ (map_transpose_le_coordinate_product S j)
variable (D : Data_1 M k) {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem product_filtration_eq_matrix_map (e e' : ℕ) :
    D.map_product_le_add_degree e e' = (int_102.Sub.wei_100 fun _ : Fin (e' - e + 1) => D.map_111 e).map (cast_int_matrix K (matrix_norm_scaling_smul e e')) := by
  rw [Data_1.map_product_le_add_degree, ← weighted_product_matrix_apply]
  congr 1
  ext
  simp [matrix_norm_scaling_smul, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow, apply_ite]
theorem cast_coefficient_matrix_eq (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (e e' : ℕ) :
    cast_int_matrix K (rectangular_polynomial_matrix (matrix_product_polynomial_1 exists_factorial_unit_threshold_of_std D.R) e e') = rectangular_polynomial_matrix D.composite_factor_eq_mul e e' := by
  have h : (matrix_product_polynomial_1 exists_factorial_unit_threshold_of_std D.R).map (Int.castRingHom K) = D.composite_factor_eq_mul := by
    simp [matrix_product_polynomial_1, Data_1.composite_factor_eq_mul, matrix_row_polynomial, Polynomial.map_prod, hg]
  ext r i
  simp only [cast_int_matrix, Matrix.map_apply, rectangular_polynomial_matrix, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem weighted_product_submodule_estimate [Infinite K] (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.arithmetic_compatibility_of_three_comparisons) :
    (D.exi_107.exi_113 (p.1, p.2)).step (D.arithmetic_compatibility_of_three_comparisons - j) =
      (((int_102.Sub.wei_100 fun _ => D.map_111 (j + 1)).map (cast_int_matrix K (matrix_norm_scaling_smul (j + 1) (j + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons)))).exi_108
        (cast_int_matrix K (rectangular_polynomial_matrix (matrix_product_polynomial_1 exists_factorial_unit_threshold_of_std D.R) (j + 1) (j + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons)))).map
          (cast_int_matrix K (binary_monomial_row p (j + 1))) := by
  have he : binary_monomial_row ((p.1 : K), (p.2 : K)) (j + 1) = cast_int_matrix K (binary_monomial_row p (j + 1)) := by
    ext; simp [binary_monomial_row]
  have hi : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.binary_monomial_pushforward, hi, D.fiber_eq_map_binary_monomial_1 _ hp, Data_1.map_product_le_add_degree_1,
    min_eq_left (by omega), product_filtration_eq_matrix_map, cast_coefficient_matrix_eq D hg, he]
end Field

theorem cast_scaled_matrix_height_bound (e e' : ℕ) : rational_matrix_height_bound (cast_int_matrix ℚ (matrix_norm_scaling_smul e e')) 1 := by
  intro r c
  simp only [cast_int_matrix, Matrix.map_apply, matrix_norm_scaling_smul, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem binary_monomial_row_height (p : ℤ × ℤ) (j : ℕ) :
    rational_matrix_height_bound (cast_int_matrix ℚ (binary_monomial_row p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [cast_int_matrix, Matrix.map_apply, binary_monomial_row]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : DenseRationalPlaceSystem} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k)

theorem polynomial_coeff_abs_bound (i : ℕ) :
    |(matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := by
  have hH : ∀ v a b, |E.exists_factorial_unit_threshold_of_std v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact PrimeMatrixMethods.abs_coeff_mul_affine_pow_le ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem paired_evaluation_power_bound (e e' : ℕ) :
    rational_matrix_height_bound (cast_int_matrix ℚ (rectangular_polynomial_matrix (matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R) e e')) ((2 * E.H) ^ (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  intro r c
  simp only [cast_int_matrix, Matrix.map_apply, rectangular_polynomial_matrix, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast polynomial_coeff_abs_bound E _
  · simp
end PrimeMatrixEstimates
end Ari_102
