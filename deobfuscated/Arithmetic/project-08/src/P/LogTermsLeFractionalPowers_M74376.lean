module

public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure CommonModulusApproximation_1 (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  lattice_height_data_1 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_two_pow_of_log_le (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma large_degree_power_bounds {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    CommonModulusApproximation_1 c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have zero_mem_ideal : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact ana_101 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (pow_le_two_pow_of_log_le c I).trans (ana_101 (by omega))
  have determinant_product_equations_of_fintype : 2 ≤ z := le_trans (ana_101 hI : 2 ^ 1 ≤ _) (zero_mem_ideal.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨determinant_product_equations_of_fintype⟩
  have adjoint_conjugate_bracket_coordinates : z ≤ z ^ 1 := (pow_one z).ge
  have sum_imaginary_smul_eq : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans zero_mem_ideal
  have conjugate_matrix_action_bound : d * 2 ≤ z ^ (d + 2) := int_cast_matrix_mul (le_pow_self _) (le_pow_self _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (padic_matrix_norm_le_one h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact ana_101 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨determinant_product_equations_of_fintype, fun α hα => ?_, zero_mem_ideal.trans_eq (pow_one z), top (int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self c) sum_imaginary_smul_eq) conjugate_matrix_action_bound) adjoint_conjugate_bracket_coordinates) (by omega),
    top (int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul zc (le_pow_self c)) conjugate_matrix_action_bound) (normalized_inverse_data_add_1 adjoint_conjugate_bracket_coordinates le_rfl)) (by omega),
    top (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self c) zero_mem_ideal) adjoint_conjugate_bracket_coordinates) (by omega), top (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self d) conjugate_matrix_action_bound) adjoint_conjugate_bracket_coordinates) (by omega),
    top (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 (int_cast_matrix_mul zc (normalized_inverse_data_add_1 adjoint_conjugate_bracket_coordinates le_rfl)) (le_pow_self 1)) (int_cast_matrix_mul (le_pow_self d) (int_cast_matrix_mul (le_pow_self 2) adjoint_conjugate_bracket_coordinates))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (pow_le_two_pow_of_log_le c I) (le_trans ?_ (ana_101 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma log_terms_le_fractional_powers {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (ana_101 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (pow_le_two_pow_of_log_le c I)
    (by positivity)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
