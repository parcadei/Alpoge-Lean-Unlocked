module

public import P.WeightedLatticeFiltration_M87319
public import P.PrimeIdealExtensionStep_M93096
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.OnePointFactorNeZero_M86677
public import P.ResidueCongrMul_M85138
public import P.TruncApply_M98531

@[expose] public section

noncomputable section
open Polynomial
namespace com_125
open Ari_102 weighted_atlas_transform PolynomialMatrices_2

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem mem_product_subspace_iff {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (deriv_eq_sum_of_weighted_sum A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold deriv_eq_sum_of_weighted_sum
  rw [PolynomialMatrixAction.mem_iinf_iff]
  refine forall_congr' fun j => ?_
  have h : arithmeticAction_1 M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show arithmeticAction_1 M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem linear_form_shift (U : ℕ → M.Sub Unit) (e : ℕ) :
    (exists_unimodular_of_eval_independent U (e + 1)).exi_108 (linear_form_mul_matrix (1 : K) 0 e) = exists_unimodular_of_eval_independent (fun j => U (j + 1)) e := by
  have hX : linear_form_mul_matrix (1 : K) 0 e = rectangular_polynomial_matrix (X ^ 1 : K[X]) e (e + 1) := by
    rw [affine_matrix_eq_coeff_matrix]; simp
  ext x
  show arithmeticAction_1 M.W (linear_form_mul_matrix (1 : K) 0 e) x ∈ (exists_unimodular_of_eval_independent U (e + 1)).1 ↔ x ∈ (exists_unimodular_of_eval_independent (fun j => U (j + 1)) e).1
  rw [hX, companion_action_prepends_zero]
  simp only [exists_unimodular_of_eval_independent]
  rw [mem_product_subspace_iff, mem_product_subspace_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem matrix_linear_form_shift {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (prime_ideal_extension_step g U (e + 1)).exi_108 (linear_form_mul_matrix (g 0 0) (g 0 1) e) = prime_ideal_extension_step g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (symmetric_power_matrix g n).det := fun n => (det_symmetric_power_ne_zero hg n).isUnit
  have key : linear_form_mul_matrix (g 0 0) (g 0 1) e * symmetric_power_matrix g e = symmetric_power_matrix g (e + 1) * linear_form_mul_matrix (1 : K) 0 e := by
    rw [linear_form_change_basis_1 hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have commutator_of_weight_vector : (symmetric_power_matrix g (e + 1))⁻¹ * linear_form_mul_matrix (g 0 0) (g 0 1) e = linear_form_mul_matrix (1 : K) 0 e * (symmetric_power_matrix g e)⁻¹ := by
    calc (symmetric_power_matrix g (e + 1))⁻¹ * linear_form_mul_matrix (g 0 0) (g 0 1) e
        = (symmetric_power_matrix g (e + 1))⁻¹ * (linear_form_mul_matrix (g 0 0) (g 0 1) e * symmetric_power_matrix g e) * (symmetric_power_matrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = linear_form_mul_matrix (1 : K) 0 e * (symmetric_power_matrix g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [prime_ideal_extension_step]
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    int_102.Sub.matrix_pullback_comp, commutator_of_weight_vector, ← int_102.Sub.matrix_pullback_comp, linear_form_shift]

theorem matrix_row_power_shift {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (prime_ideal_extension_step g U e'').exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g 0 ^ m) e e'') = prime_ideal_extension_step g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (matrix_row_polynomial g 0 ^ m).natDegree + e ≤ e + m := by
      have := PolynomialMatrices_1.nat_degree_row_pow_le g 0 m; omega
    rw [pow_succ', ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul (matrix_row_polynomial g 0) hp (e + (m + 1)), ← int_102.Sub.matrix_pullback_comp]
    have hl : rectangular_polynomial_matrix (matrix_row_polynomial g 0) (e + m) (e + (m + 1)) = linear_form_mul_matrix (g 0 0) (g 0 1) (e + m) :=
      (affine_matrix_eq_coeff_matrix _ _ _).symm
    rw [hl]
    erw [matrix_linear_form_shift hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem coefficient_matrix_map_mul {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (prime_ideal_extension_step g U e'').exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g' 0 ^ m) e e'') = prime_ideal_extension_step g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (matrix_row_polynomial g' 0 ^ m).natDegree + e ≤ e + m := by
      have := PolynomialMatrices_1.nat_degree_row_pow_le g' 0 m; omega
    rw [pow_succ', ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul (matrix_row_polynomial g' 0) hp (e + (m + 1)), ← int_102.Sub.matrix_pullback_comp]
    have hl : rectangular_polynomial_matrix (matrix_row_polynomial g' 0) (e + m) (e + (m + 1)) = linear_form_mul_matrix (g' 0 0) (g' 0 1) (e + m) :=
      (affine_matrix_eq_coeff_matrix _ _ _).symm
    rw [hl]
    erw [map_linear_form_matrix hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem row_minor_estimate {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (integral_and_residue_independent : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * integral_and_residue_independent w 0 1 - g 0 1 * integral_and_residue_independent w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (prime_ideal_extension_step g U e'').exi_108 (rectangular_polynomial_matrix (∏ w ∈ S, matrix_row_polynomial (integral_and_residue_independent w) 0 ^ s w) e e'') = prime_ideal_extension_step g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, matrix_row_polynomial (integral_and_residue_independent w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => matrix_row_polynomial (integral_and_residue_independent w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (matrix_row_polynomial (integral_and_residue_independent w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => PolynomialMatrices_1.nat_degree_row_pow_le _ 0 _
      omega
    rw [← PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ hp e'', ← int_102.Sub.matrix_pullback_comp,
      coefficient_matrix_map_mul hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end com_125
