module
public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type}

def exists_independent_test_columns (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem matrix_mul_test_columns (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    rectangular_polynomial_matrix p n n' * exists_independent_test_columns f n = exists_independent_test_columns (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix, exists_independent_test_columns]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_degree_mul_x_pow_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem polynomial_coefficient_matrix_mul (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    rectangular_polynomial_matrix p' e' e'' * rectangular_polynomial_matrix p e e' = rectangular_polynomial_matrix (p' * p) e e'' := by
  refine (matrix_mul_test_columns p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (nat_degree_mul_x_pow_le p i).trans_lt (by omega)) e'').trans (by ext r i; simp [exists_independent_test_columns, rectangular_polynomial_matrix, mul_assoc])

theorem trunc_eq_of_coeff_vanish (q e : ℕ) : trunc K q e = rectangular_polynomial_matrix 1 e q := by
  ext i j; simp [trunc, rectangular_polynomial_matrix, coeff_X_pow]

theorem coefficient_matrix_one_diag (e : ℕ) : rectangular_polynomial_matrix (1 : K[X]) e e = 1 := by
  ext i j; simp [rectangular_polynomial_matrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coefficients {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * exists_independent_test_columns f n = exists_independent_test_columns f q := by
  simpa [trunc_eq_of_coeff_vanish] using matrix_mul_test_columns 1 hf q

theorem trunc_mul_coefficient_matrix {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * rectangular_polynomial_matrix p e e' = rectangular_polynomial_matrix p e q := by
  rw [trunc_eq_of_coeff_vanish, polynomial_coefficient_matrix_mul _ hp, one_mul]

theorem coeff_matrix_mul_trunc (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    rectangular_polynomial_matrix (r * X ^ i) q n * trunc K q e = rectangular_polynomial_matrix (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem trunc_mul_trunc_1 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_of_coeff_vanish] using coeff_matrix_mul_trunc (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem arithmetic_trunc_apply (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    arithmeticAction_1 M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [binary_map_apply_eq_sum, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem monomial_matrix_apply (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [binary_map_apply_eq_sum, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem shift_kernel_eq_map_top (i q : ℕ) :
    exi_108 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (rectangular_polynomial_matrix (X ^ i) q (q + i)) := by
  ext x
  rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, subfield_condition_top _, funext fun r => ?_⟩, ?_⟩
  · rw [monomial_matrix_apply]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [arithmetic_trunc_apply] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [arithmetic_trunc_apply, monomial_matrix_apply]

theorem shift_kernel_eq_bot (i q : ℕ) : exi_108 (rectangular_polynomial_matrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => mem_bot_of_empty_variables.2 (funext fun j => ?_)
  simpa [monomial_matrix_apply] using congrFun ((mem_matrix_preimage_iff.trans mem_bot_of_empty_variables).1 hy) ⟨j + i, by omega⟩

theorem nat_degree_linear_factor_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem row_product_nat_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, matrix_row_polynomial, matrix_row_polynomial, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem matrix_row_power_expansion (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symmetric_power_matrix g e =
    exists_independent_test_columns (fun j : Fin e => matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coefficients (row_product_nat_degree_lt g) n

variable {a : Inv_100 M}

private theorem affine_matrix_eq_coeff_matrix (α β : K) (e : ℕ) : linear_form_mul_matrix α β e = rectangular_polynomial_matrix (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [linear_form_mul_matrix, rectangular_polynomial_matrix, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem divisor_degree_bound_of_saturated (h : a.IsSaturated_1) : a.divisor_degree_bound := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show linear_form_mul_matrix (0 : K) 0 e = 0 by ext; simp [linear_form_mul_matrix]]
  · exact map_le_iff_le_comap_2.2 (h α β e hab).ge

theorem map_shift_le (h : a.divisor_degree_bound) (e d : ℕ) : ∀ k ≤ d, (a e).map (rectangular_polynomial_matrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, coefficient_matrix_one_diag]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := int_102.Sub.ring_map_comp_compatible (rectangular_polynomial_matrix (C α * X + C β) (e + d) (e + d + 1)) (rectangular_polynomial_matrix (X ^ k') e (e + d)) (a e)
    rw [polynomial_coefficient_matrix_mul _ (by simp; omega), hX, ← affine_matrix_eq_coeff_matrix] at hm
    rw [← add_assoc, ← hm]
    exact (map_monomial_1 _ (ih k' hk')).trans (h α β _)

private theorem polynomial_coefficient_matrix_sum (p : K[X]) (e e' : ℕ) :
    rectangular_polynomial_matrix p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • rectangular_polynomial_matrix (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [rectangular_polynomial_matrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, rectangular_polynomial_matrix, mul_assoc]

theorem map_polynomial_le_of_map_variable_le (h : a.divisor_degree_bound) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (rectangular_polynomial_matrix p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => mem_bot_of_empty_variables.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [polynomial_coefficient_matrix_sum]
  exact map_sum_le_1 _ _ fun k hk =>
    (map_smul_le _ _ _).trans (map_shift_le h e d k (by simp at hk; omega))

structure PolynomialComapCompatibility (a : Inv_100 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').exi_108 (rectangular_polynomial_matrix p e e') = a e

theorem PolynomialComapCompatibility.tendsto_of_flat_valuation_transfer : PolynomialComapCompatibility a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, coefficient_matrix_one_diag, comap_valuation_eq_one_iff_3]⟩

theorem PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials (h : a.IsSaturated_1) {α β : K} (h₀ : (α, β) ≠ 0) : PolynomialComapCompatibility a (C α * X + C β) 1 :=
  ⟨nat_degree_linear_factor_le_one α β, fun e _ he => he ▸ affine_matrix_eq_coeff_matrix α β e ▸ h α β e h₀⟩

theorem PolynomialComapCompatibility.mul {p p' : K[X]} {d d' : ℕ} (h : PolynomialComapCompatibility a p d) (h' : PolynomialComapCompatibility a p' d') : PolynomialComapCompatibility a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← polynomial_coefficient_matrix_mul p (e' := e + d') (by have := h'.deg; omega), ← matrix_pullback_comp,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem PolynomialComapCompatibility.witt_filtration_finset_prod {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, PolynomialComapCompatibility a (p j) (d j)) :
    PolynomialComapCompatibility a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PolynomialComapCompatibility.tendsto_of_flat_valuation_transfer
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem PolynomialComapCompatibility.pow {p : K[X]} (h : PolynomialComapCompatibility a p 1) (n : ℕ) : PolynomialComapCompatibility a (p ^ n) n := by
  simpa using PolynomialComapCompatibility.witt_filtration_finset_prod (Finset.range n) fun _ => h

theorem PolynomialComapCompatibility.polynomial_size_x_pow (h : a.IsSaturated_1) (n : ℕ) : PolynomialComapCompatibility a (X ^ n) n := by
  simpa using (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials h (α := 1) (β := 0) (by simp)).pow n

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
