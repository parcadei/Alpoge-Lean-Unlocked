import P.FinsumOverFiberEqBaseAddIte_M06603
import P.HomogeneousOneFinZeroEqZero_M35511
import P.EqConstOfHomogeneousZero_M29567
import P.ResolutionStepOfSmooth_M31424
import P.HomogeneousMatrixSubstitution_M69573
import P.ExistsNonzeroMultihomogeneousEval_M42996
import P.FinSuccEquivRenameSucc_M04532
import P.HomogeneousCoeffFinSucc_M49760
import P.NatDegreeFinSuccLeOfHomogeneous_M57682
import P.EvalAuxiliaryGraphPolynomial_M73724
import P.FinSuccEquivRenameSucc_M26257
import P.ExistsSmallExceptionalSet_M33386

namespace w_arith.witt_homogeneous_certificate

open MvPolynomial operator_compatibility

private def iterated_square_bound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => iterated_square_bound q (m ^ 2) + m - 1

private theorem iterated_square_bound_pos : ∀ q m, 0 < m → 0 < iterated_square_bound q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := iterated_square_bound_pos q (m ^ 2) (pow_pos hm 2)
    simp only [iterated_square_bound]
    omega

private theorem iterated_square_bound_le : ∀ q m, 0 < m → iterated_square_bound q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [iterated_square_bound]
  | q + 1, m, hm => by
    have ih := iterated_square_bound_le q (m ^ 2) (pow_pos hm 2)
    have ten_101 : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [ten_101] at ih
    simp only [iterated_square_bound]
    rw [add_mul, one_mul]
    omega

private theorem iterated_square_polynomial_estimate : ∀ q m, 0 < m → homogeneous_mem_span_of_trivial_common_zero q m (iterated_square_bound q m)
  | 0, m, _ => multivariate_polynomial_bound_17 m
  | q + 1, m, hm =>
    polynomial_transformation_condition_holds linear_substitution_composition q m _
      (multivariate_polynomial_estimate_25 homogeneous_ideal_degree_monotone resultant_mem_span_1 resultant_homogeneous resultant_zero_lifting mv_polynomial_identity_1 homogeneous_division_theorem q m _ hm
        (iterated_square_bound_pos q (m ^ 2) (pow_pos hm 2)) (iterated_square_polynomial_estimate q (m ^ 2) (pow_pos hm 2)))

theorem exists_positive_integer_of_no_common_zero : homogeneous_mem_span_of_common_zeros := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact multivariate_polynomial_bound_17 0 ι K f hf hz g (by simpa [number_field_degree_bound] using hg)
    | succ q => exact multivariate_degree_condition_13 q _ ι K f hf hz g hg
  · exact homogeneous_ideal_degree_monotone K q (iterated_square_bound q m) (number_field_degree_bound q m) _ (iterated_square_bound_le q m hm)
      (fun g' hg' => iterated_square_polynomial_estimate q m hm ι K f hf hz g' hg') g hg

end w_arith.witt_homogeneous_certificate
