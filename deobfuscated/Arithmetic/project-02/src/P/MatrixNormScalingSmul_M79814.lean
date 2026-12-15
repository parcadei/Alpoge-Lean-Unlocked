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

def matrix_product_polynomial_1 (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, matrix_row_polynomial (exists_factorial_unit_threshold_of_std v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem weighted_product_matrix_apply {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((int_102.Sub.wei_100 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : arithmeticAction_1 M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, arithmeticAction_1 M.W (t j) fun i => x (i, j) := by
      funext r
      simp [binary_map_apply_eq_sum, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, mem_weighted_product_iff.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (reindex_matrix K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, reindex_matrix]
    rw [block, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ (map_transpose_le_coordinate_product S j)

variable (D : Data_1 M k) {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem product_filtration_eq_matrix_map (e e' : ℕ) :
    D.map_product_le_add_degree e e' = (int_102.Sub.wei_100 fun _ : Fin (e' - e + 1) => D.map_111 e).map (cast_int_matrix K (matrix_norm_scaling_smul e e')) := by
  rw [Data_1.map_product_le_add_degree, ← weighted_product_matrix_apply]
  congr 1
  ext r p
  simpa [matrix_norm_scaling_smul] using (congrFun₂ (map_polynomial_coefficient_matrix (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem cast_coefficient_matrix_eq (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (e e' : ℕ) :
    cast_int_matrix K (rectangular_polynomial_matrix (matrix_product_polynomial_1 exists_factorial_unit_threshold_of_std D.R) e e') = rectangular_polynomial_matrix D.composite_factor_eq_mul e e' := by
  refine (map_polynomial_coefficient_matrix (Int.castRingHom K) _ e e').trans (congrArg (rectangular_polynomial_matrix · e e') ?_)
  simp [matrix_product_polynomial_1, Data_1.composite_factor_eq_mul, matrix_row_polynomial, hg, Polynomial.map_prod]

theorem weighted_product_submodule_estimate [Infinite K] (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.arithmetic_compatibility_of_three_comparisons) :
    (D.exi_107.exi_113 (p.1, p.2)).step (D.arithmetic_compatibility_of_three_comparisons - j) =
      (((int_102.Sub.wei_100 fun _ => D.map_111 (j + 1)).map (cast_int_matrix K (matrix_norm_scaling_smul (j + 1) (j + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons)))).exi_108
        (cast_int_matrix K (rectangular_polynomial_matrix (matrix_product_polynomial_1 exists_factorial_unit_threshold_of_std D.R) (j + 1) (j + 1 + 2 * D.arithmetic_compatibility_of_three_comparisons)))).map (cast_int_matrix K (binary_monomial_row p (j + 1))) := by
  have idx : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show (D.arithmetic_compatibility_of_three_comparisons - j : ℝ) = ((D.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.binary_monomial_pushforward, idx, D.fiber_eq_map_binary_monomial_1 _ hp, Data_1.map_product_le_add_degree_1, min_eq_left (by omega), ← product_filtration_eq_matrix_map, cast_coefficient_matrix_eq D hg]
  exact congrArg (int_102.Sub.map · _) (map_binary_monomial_row (Int.castRingHom K) p _).symm
end Field

theorem cast_scaled_matrix_height_bound (e e' : ℕ) : rational_matrix_height_bound (cast_int_matrix ℚ (matrix_norm_scaling_smul e e')) 1 := by
  intro r p
  simp only [matrix_norm_scaling_smul, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem binary_monomial_row_height (p : ℤ × ℤ) (j : ℕ) :
    rational_matrix_height_bound (cast_int_matrix ℚ (binary_monomial_row p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (binary_monomial_row p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [binary_monomial_row, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : DenseRationalPlaceSystem} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k)

theorem polynomial_coeff_abs_bound (i : ℕ) : |(matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, matrix_row_polynomial (E.exists_factorial_unit_threshold_of_std v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s wed_100 ih =>
      intro i
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100, mul_comm, mul_add, add_comm, pow_add]
      exact PrimeMatrixMethods.abs_coeff_mul_affine_pow_le ih (PrimeMatrixMethods.abs_matrix_entry_le E v 0 0) (PrimeMatrixMethods.abs_matrix_entry_le E v 0 1) _ i
  exact part Finset.univ i

theorem paired_evaluation_power_bound (e e' : ℕ) :
    rational_matrix_height_bound (cast_int_matrix ℚ (rectangular_polynomial_matrix (matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R) e e')) ((2 * E.H) ^ (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  intro r i
  have int : |rectangular_polynomial_matrix (matrix_product_polynomial_1 E.exists_factorial_unit_threshold_of_std E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.arithmetic_compatibility_of_three_comparisons) := by
    rw [rectangular_polynomial_matrix, coeff_mul_X_pow']
    split_ifs
    · exact polynomial_coeff_abs_bound E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end PrimeMatrixEstimates
end Ari_102
