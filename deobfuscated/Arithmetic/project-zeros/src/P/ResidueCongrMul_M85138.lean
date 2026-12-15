module
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform.PolynomialMatrices_1
variable {A : Type} [CommRing A]

def eval_two_relation_of_algebraic_coefficients (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem sum_coeff_mul_pow_eq_of_degree_lt_1 {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if n = i then f.coeff i else 0), Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · exact (coeff_eq_zero_of_degree_lt
      (hf.trans_le (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)))).symm

theorem degree_mul_lt_add_1 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  by_cases h0 : f = 0
  · simp [h0]
  have hfe : f.natDegree < e := (natDegree_lt_iff_degree_lt h0).2 hf
  have h : (q * f).natDegree < e + m := natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_pow_lt_of_fin {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.isLt)

theorem dimension_mul_polynomial (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    rectangular_polynomial_matrix q e e' *ᵥ eval_two_relation_of_algebraic_coefficients e f = eval_two_relation_of_algebraic_coefficients e' (q * f) := by
  funext r
  conv_rhs => rw [← sum_coeff_mul_pow_eq_of_degree_lt_1 hf]
  simp only [mulVec, dotProduct, rectangular_polynomial_matrix, eval_two_relation_of_algebraic_coefficients, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem matrix_row_nat_degree_le_one (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (matrix_row_polynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem nat_degree_row_pow_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (matrix_row_polynomial g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (matrix_row_nat_degree_le_one g i)

theorem row_polynomial_product_degree_lt (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)).degree < e := by
  have h0 := nat_degree_row_pow_le g 0 j
  have h1 := nat_degree_row_pow_le g 1 (e - 1 - j)
  have hj := j.isLt
  have h : (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j)).natDegree < e :=
    natDegree_mul_le.trans_lt (by omega)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem exists_polynomial_of_coefficients {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = eval_two_relation_of_algebraic_coefficients e f := by
  refine ⟨∑ i : Fin e, C (x i) * X ^ (i : ℕ), degree_sum_fin_lt x, funext fun i => ?_⟩
  simp [eval_two_relation_of_algebraic_coefficients, Fin.val_inj]

theorem eq_of_truncated_polynomial_eq {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : eval_two_relation_of_algebraic_coefficients e f = eval_two_relation_of_algebraic_coefficients e f') : f = f' := by
  rw [← sum_coeff_mul_pow_eq_of_degree_lt_1 hf, ← sum_coeff_mul_pow_eq_of_degree_lt_1 hf']
  exact Finset.sum_congr rfl fun i _ => by rw [show f.coeff i = f'.coeff i from congrFun h i]

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem generating_point_specialization (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i) (d + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.1 ^ i * p.2 ^ j * f.coeff i)]
  simp only [val, homogenize, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun kl _ => ?_
  simp [Finsupp.prod_pow, Fin.prod_univ_two]
  ring

theorem residue_congr_mul (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  simp only [val, homogenize_mul _ _ h h', map_mul]

theorem eval_matrix_row_polynomial (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (matrix_row_polynomial g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [generating_point_specialization, matrix_row_polynomial, Fin.sum_univ_two, coeff_X, coeff_C]
  ring

theorem val_row_polynomial_pow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (matrix_row_polynomial g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [generating_point_specialization]
  | succ n ih =>
    rw [pow_succ, residue_congr_mul p (nat_degree_row_pow_le g i n) (matrix_row_nat_degree_le_one g i), ih, eval_matrix_row_polynomial, pow_succ]

theorem matrix_row_polynomial_map {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (matrix_row_polynomial g i).map φ = matrix_row_polynomial (g.map φ) i := by
  simp [matrix_row_polynomial]

theorem map_symmetric_power_matrix {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symmetric_power_matrix g e).map φ = symmetric_power_matrix (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, symmetric_power_matrix, ← matrix_row_polynomial_map, ← Polynomial.map_pow, ← Polynomial.map_mul,
    Polynomial.coeff_map]

theorem binary_monomial_row_mul_symmetric_power (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : binary_monomial_row p e * symmetric_power_matrix γ e =
    binary_monomial_row (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  cases e with
  | zero => exact j.elim0
  | succ k =>
    have hj : (j : ℕ) + (k - j) = k := by omega
    have h := residue_congr_mul p (nat_degree_row_pow_le γ 0 j) (nat_degree_row_pow_le γ 1 (k - j))
    rw [hj, val_row_polynomial_pow, val_row_polynomial_pow, generating_point_specialization] at h
    simp only [Matrix.mul_apply, binary_monomial_row, symmetric_power_matrix, add_tsub_cancel_right]
    exact h

theorem matrix_row_polynomial_expansion (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    symmetric_power_matrix g e *ᵥ y = eval_two_relation_of_algebraic_coefficients e (∑ j, C (y j) * (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, symmetric_power_matrix, eval_two_relation_of_algebraic_coefficients, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem row_polynomial_mul (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    matrix_row_polynomial (g * γ) i = C (g i 0) * matrix_row_polynomial γ 0 + C (g i 1) * matrix_row_polynomial γ 1 := by
  simp only [matrix_row_polynomial, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem symmetric_power_matrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : symmetric_power_matrix (g * γ) e = symmetric_power_matrix γ e * symmetric_power_matrix g e := by
  ext i j
  have h := congrFun (congrFun (binary_monomial_row_mul_symmetric_power (g.map C) (matrix_row_polynomial γ 0, matrix_row_polynomial γ 1) e) ()) j
  rw [← map_symmetric_power_matrix] at h
  simp only [Matrix.mul_apply, binary_monomial_row, Matrix.map_apply] at h
  change (matrix_row_polynomial (g * γ) 0 ^ (j : ℕ) * matrix_row_polynomial (g * γ) 1 ^ (e - 1 - j)).coeff i = _
  rw [row_polynomial_mul, row_polynomial_mul, ← h, finsetSum_coeff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul_C]
  rfl

theorem symmetric_power_matrix_one (e : ℕ) : symmetric_power_matrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [symmetric_power_matrix, matrix_row_polynomial, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

theorem det_symmetric_power_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (symmetric_power_matrix g e).det ≠ 0 := by
  have h : symmetric_power_matrix g e * symmetric_power_matrix g⁻¹ e = 1 := by
    rw [← symmetric_power_matrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), symmetric_power_matrix_one]
  intro h0
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

end Ari_102.weighted_atlas_transform.PolynomialMatrices_1
