module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.ExistsFactorialMatrixFactorization_M51405

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

def progression_eval_matrix {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem matrix_embedding_unipotent_translation {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    progression_eval_matrix P u q e = toPol_101 (integer_power_matrix P 0 q e) * symmetric_power_matrix !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (binary_monomial_row_mul_symmetric_power (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [binary_monomial_row, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((integer_power_matrix P 0 q e i k : ℤ) : O) * symmetric_power_matrix !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [integer_power_matrix]

theorem exists_matrix_factorization_1 {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (real_polynomial_pair_set_condition : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      progression_eval_matrix P u q e = toPol_101 V * real_polynomial_pair_set_condition ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ real_polynomial_pair_set_condition i j -
        (toPol_101 (trunc ℤ q e) * symmetric_power_matrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨h_arg_4148, V, L, h1, h2, h3, h4⟩ := com_125.exists_factorial_matrix_factorization P hP 0 hq e
  refine ⟨toPol_101 h_arg_4148 * symmetric_power_matrix !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [matrix_embedding_unipotent_translation, h1]
    have hm : toPol_101 (V * h_arg_4148) = (toPol_101 V : Matrix (Fin q) (Fin q) O) * toPol_101 h_arg_4148 :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, toPol_101 h_arg_4148 i k * symmetric_power_matrix !![(1 : O), u; 0, 1] e k j) -
      ∑ k, toPol_101 (trunc ℤ q e) i k * symmetric_power_matrix !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : symmetric_power_matrix !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact symmetric_power_matrix_one e
    have h_loc_24669 : (P : ℤ) ∣ h_arg_4148 i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have abv_100 : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [abv_100] at h5
    obtain ⟨c, hc⟩ := h_loc_24669
    refine ⟨(c : O), ?_⟩
    simp only [toPol_101, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end com_125.Field
