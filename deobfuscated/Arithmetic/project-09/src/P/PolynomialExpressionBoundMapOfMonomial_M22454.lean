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
  ext i j
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix, exists_independent_test_columns]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_degree_mul_x_pow_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem polynomial_coefficient_matrix_mul (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    rectangular_polynomial_matrix p' e' e'' * rectangular_polynomial_matrix p e e' = rectangular_polynomial_matrix (p' * p) e e'' := by
  refine (matrix_mul_test_columns p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := nat_degree_mul_x_pow_le p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem trunc_eq_of_coeff_vanish (q e : ℕ) : trunc K q e = rectangular_polynomial_matrix 1 e q := by
  ext i j
  simp [trunc, rectangular_polynomial_matrix, coeff_X_pow]

theorem coefficient_matrix_one_diag (e : ℕ) : rectangular_polynomial_matrix (1 : K[X]) e e = 1 := by
  ext i j
  simp [rectangular_polynomial_matrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coefficients {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * exists_independent_test_columns f n = exists_independent_test_columns f q := by
  simp only [trunc_eq_of_coeff_vanish, matrix_mul_test_columns 1 hf, one_mul]

theorem trunc_mul_coefficient_matrix {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * rectangular_polynomial_matrix p e e' = rectangular_polynomial_matrix p e q := by
  rw [trunc_eq_of_coeff_vanish, polynomial_coefficient_matrix_mul 1 hp, one_mul]

theorem coeff_matrix_mul_trunc (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    rectangular_polynomial_matrix (r * X ^ i) q n * trunc K q e = rectangular_polynomial_matrix (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), rectangular_polynomial_matrix, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem trunc_mul_trunc_1 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_of_coeff_vanish] using coeff_matrix_mul_trunc (1 : K[X]) (i := 0) h e

theorem shift_kernel_eq_map_top (i q : ℕ) :
    exi_108 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (rectangular_polynomial_matrix (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, subfield_condition_top _, funext fun r => ?_⟩
    simp only [binary_map_apply_eq_sum, rectangular_polynomial_matrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx)) ⟨r, hr⟩
      rw [binary_map_apply_eq_sum, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← map_le_iff_le_comap_2, int_102.Sub.ring_map_comp_compatible, trunc_mul_coefficient_matrix (by simp [add_comm])]
    have : rectangular_polynomial_matrix (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, map_zero_matrix]

theorem shift_kernel_eq_bot (i q : ℕ) : exi_108 (rectangular_polynomial_matrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  polynomial_matrix_map_bound (pow_ne_zero i X_ne_zero) q i (by simp)

theorem nat_degree_linear_factor_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem row_product_nat_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (matrix_row_polynomial g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (nat_degree_linear_factor_le_one (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem matrix_row_power_expansion (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symmetric_power_matrix g e =
    exists_independent_test_columns (fun j : Fin e => matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coefficients (row_product_nat_degree_lt g) n

variable {a : Inv_100 M}

theorem divisor_degree_bound_of_saturated (h : a.IsSaturated_1) : a.divisor_degree_bound := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : linear_form_mul_matrix (0 : K) 0 e = 0 := by
      ext i j
      simp [linear_form_mul_matrix]
    rw [this, map_zero_matrix]
    exact bot_le
  · exact map_le_iff_le_comap_2.2 (h α β e h₀).ge

theorem map_shift_le (h : a.divisor_degree_bound) (e d : ℕ) : ∀ k ≤ d, (a e).map (rectangular_polynomial_matrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show rectangular_polynomial_matrix (1 : K[X]) e (e + 0) = 1 from coefficient_matrix_one_diag e, int_102.Sub.map_one_1]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (rectangular_polynomial_matrix ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← polynomial_coefficient_matrix_mul _ (e' := e + d) (by simp; omega), ← int_102.Sub.ring_map_comp_compatible, ← affine_matrix_eq_coeff_matrix]
      exact (map_monomial_1 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem map_polynomial_le_of_map_variable_le (h : a.divisor_degree_bound) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (rectangular_polynomial_matrix p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (rectangular_polynomial_matrix p 0 e') 0, map_zero_matrix]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : rectangular_polynomial_matrix p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • rectangular_polynomial_matrix (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [rectangular_polynomial_matrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, rectangular_polynomial_matrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact map_sum_le_1 _ _ fun k hk => (map_smul_le _ _ _).trans
    (map_shift_le h e d k (by have := Finset.mem_range.1 hk; omega))

structure PolynomialComapCompatibility (a : Inv_100 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').exi_108 (rectangular_polynomial_matrix p e e') = a e

theorem PolynomialComapCompatibility.tendsto_of_flat_valuation_transfer : PolynomialComapCompatibility a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]⟩

theorem PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials (h : a.IsSaturated_1) {α β : K} (h₀ : (α, β) ≠ 0) : PolynomialComapCompatibility a (C α * X + C β) 1 :=
  ⟨nat_degree_linear_factor_le_one α β, by rintro e _ rfl; rw [← affine_matrix_eq_coeff_matrix]; exact h α β e h₀⟩

theorem PolynomialComapCompatibility.mul {p p' : K[X]} {d d' : ℕ} (h : PolynomialComapCompatibility a p d) (h' : PolynomialComapCompatibility a p' d') : PolynomialComapCompatibility a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← polynomial_coefficient_matrix_mul p (e' := e + d') (by have := h'.deg; omega), ← matrix_pullback_comp,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem PolynomialComapCompatibility.pow {p : K[X]} (h : PolynomialComapCompatibility a p 1) (n : ℕ) : PolynomialComapCompatibility a (p ^ n) n := by
  induction n with
  | zero => simpa using PolynomialComapCompatibility.tendsto_of_flat_valuation_transfer
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem PolynomialComapCompatibility.witt_filtration_finset_prod {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, PolynomialComapCompatibility a (p j) (d j)) :
    PolynomialComapCompatibility a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolynomialComapCompatibility.tendsto_of_flat_valuation_transfer
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem PolynomialComapCompatibility.polynomial_size_x_pow (h : a.IsSaturated_1) (n : ℕ) : PolynomialComapCompatibility a (X ^ n) n := by
  simpa using (PolynomialComapCompatibility.polynomial_expression_bound_map_of_monomials h (α := 1) (β := 0) (by simp)).pow n

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
