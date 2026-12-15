module

public import P.ExistsUniquePowerSeriesLift_M14884
public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants

variable {k : ℕ} (node : Fin k → ℤ)

private theorem monic_auxiliary_int_polynomial : (auxiliary_int_polynomial node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem auxiliary_polynomial_nat_degree : (auxiliary_int_polynomial node).natDegree = k := by
  unfold auxiliary_int_polynomial
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem monic_auxiliary_power_mul (i j : ℕ) : (Polynomial.X ^ i * auxiliary_int_polynomial node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((monic_auxiliary_int_polynomial node).pow j)

private theorem nat_degree_auxiliary_monomial (i j : ℕ) : (Polynomial.X ^ i * auxiliary_int_polynomial node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((monic_auxiliary_int_polynomial node).pow j), natDegree_X_pow,
    (monic_auxiliary_int_polynomial node).natDegree_pow, auxiliary_polynomial_nat_degree, Nat.mul_comm]

private theorem flattened_index_val {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (box_index_equiv R p : ℕ) = p.2 + k * p.1 := rfl

theorem ternary_matrix_eq_zero_of_lt {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (box_index_equiv R p : ℕ) < n) :
    ternary_matrix_1 node R n p = 0 := by
  simp only [ternary_matrix_1, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [nat_degree_auxiliary_monomial]
  rw [flattened_index_val] at h
  exact h

theorem ternary_matrix_diagonal {R : ℕ} (p : Fin (2 * R) × Fin k) : ternary_matrix_1 node R (box_index_equiv R p) p = 1 := by
  simp only [ternary_matrix_1, Matrix.of_apply]
  rw [flattened_index_val, ← nat_degree_auxiliary_monomial]
  apply Monic.coeff_natDegree
  exact monic_auxiliary_power_mul ..

theorem exists_local_matrix_preimage {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, arithmeticAction_1 W (cast_int_matrix ℚ (ternary_matrix_1 node R)) x = y ∧
      ∀ p, d < (box_index_equiv R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := cast_int_matrix ℚ (ternary_matrix_1 node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := box_index_equiv R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((ternary_matrix_1 node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have h_loc_16003 : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, ternary_matrix_eq_zero_of_lt node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := ternary_matrix_diagonal node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have dif_105 : B'.det = 1 := by
    rw [det_of_isUpperTriangular h_loc_16003]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [dif_105]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have h_loc_4331 : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h_loc_16003
  refine ⟨fun p => arithmeticAction_1 W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : arithmeticAction_1 W B' (arithmeticAction_1 W B'⁻¹ y) = arithmeticAction_1 W B (fun p => arithmeticAction_1 W B'⁻¹ y (e p)) := by
      rw [hB', arithmetic_action_submatrix]
      rfl
    rw [← h2, ← matrix_mul_action_eq_comp_apply, hmul, one_matrix_action]
  · intro p hp
    show arithmeticAction_1 W B'⁻¹ y (e p) = 0
    rw [binary_map_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [h_loc_4331 hlt, _root_.zero_smul]


end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5
