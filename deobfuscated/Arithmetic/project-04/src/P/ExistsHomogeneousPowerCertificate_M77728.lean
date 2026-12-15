module
public import P.DerivationComplementOfBracket_M55143

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def auxiliary_prime_polynomial (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (auxiliary_prime_polynomial d k).1 + C d * (auxiliary_prime_polynomial d k).2, (auxiliary_prime_polynomial d k).1 + X * (auxiliary_prime_polynomial d k).2)

private theorem matrix_pow_eq_scalar_add_smul (blo_104 : zmod_two_by_two_matrix_condition J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (auxiliary_prime_polynomial (-J.det) k).1.eval t • 1 + (auxiliary_prime_polynomial (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [auxiliary_prime_polynomial]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [auxiliary_prime_polynomial, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      zmod_two_by_two_matrix_condition.torsion_matrix_sq_eq_neg_det_smul blo_104, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem residue_polynomial_degree_coeff (d : ZMod p) (k : ℕ) :
    (auxiliary_prime_polynomial d k).1.natDegree ≤ k ∧ (auxiliary_prime_polynomial d k).1.coeff k = 1 ∧
      (auxiliary_prime_polynomial d k).2.natDegree ≤ k - 1 ∧ (auxiliary_prime_polynomial d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [auxiliary_prime_polynomial]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, one_sub_commutes_ad⟩ := ih
    rcases k with _ | m
    · simp [auxiliary_prime_polynomial]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ one_sub_commutes_ad ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [auxiliary_prime_polynomial, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [auxiliary_prime_polynomial, coeff_add, coeff_X_mul, hPc, one_sub_commutes_ad]
        push_cast
        ring

theorem zmod_two_by_two_matrix_condition.exists_homogeneous_power_certificate (blo_104 : zmod_two_by_two_matrix_condition J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (residue_polynomial_degree_coeff _ k).2.2.1, (residue_polynomial_degree_coeff _ k).2.2.2, matrix_pow_eq_scalar_add_smul blo_104 k⟩

end Corollaries_1.SubspaceDegree
