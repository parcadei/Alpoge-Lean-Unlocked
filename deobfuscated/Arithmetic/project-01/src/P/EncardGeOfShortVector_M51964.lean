module

public import P.FieldRangeLeOfRatiosGenerate_M75980
import P.ResidueCongrMul_M85138

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixFamilies
variable {A : Type} [CommRing A] {μ ι κ : Type}

def encard_ge_of_short_vector (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_convolution_matrix_apply {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * encard_ge_of_short_vector A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [encard_ge_of_short_vector]
  · rw [encard_ge_of_short_vector, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem product_column_eq_mul_coeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (encard_ge_of_short_vector A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← PolynomialMatrices_1.sum_coeff_mul_pow_eq_of_degree_lt_1 hf, ← PolynomialMatrices_1.sum_coeff_mul_pow_eq_of_degree_lt_1 hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, encard_ge_of_short_vector]
  simp

theorem coeff_matrix_mul_kronecker {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : encard_ge_of_short_vector A e e' n * rectangular_polynomial_matrix q (d + 1) e ⊗ₖ rectangular_polynomial_matrix q' (d' + 1) e' =
      rectangular_polynomial_matrix (q * q') (d + d' + 1) n * encard_ge_of_short_vector A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (PolynomialMatrices_1.degree_mul_lt_add_1 (q := q) le_rfl (PolynomialMatrices_1.degree_pow_lt_of_fin i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [product_column_eq_mul_coeff _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    mul_convolution_matrix_apply _ _ i j (by omega), rectangular_polynomial_matrix, mul_mul_mul_comm, pow_add]

theorem power_matrix_factorization (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    encard_ge_of_short_vector A (d + 1) (d' + 1) (d + d' + 1) * symmetric_power_matrix g (d + 1) ⊗ₖ symmetric_power_matrix g (d' + 1) =
      symmetric_power_matrix g (d + d' + 1) * encard_ge_of_short_vector A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [product_column_eq_mul_coeff _ _ r i j (PolynomialMatrices_1.row_polynomial_product_degree_lt g i) (PolynomialMatrices_1.row_polynomial_product_degree_lt g j) (fun _ => rfl) fun _ => rfl,
    mul_convolution_matrix_apply _ _ i j (by omega), symmetric_power_matrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem binary_monomial_row_tensor (p : A × A) (d d' : ℕ) :
    binary_monomial_row p (d + d' + 1) * encard_ge_of_short_vector A (d + 1) (d' + 1) (d + d' + 1) =
      complexity_select_option A (fun _ : Unit => ((), ())) * binary_monomial_row p (d + 1) ⊗ₖ binary_monomial_row p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [mul_convolution_matrix_apply _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, binary_monomial_row, binary_monomial_row, binary_monomial_row, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [complexity_select_option]

end PolynomialMatrixFamilies
end weighted_atlas_transform
end Ari_102
