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
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma large_degree_power_bounds {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    CommonModulusApproximation_1 c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have h_ne_zero_373 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact ana_101 (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (pow_le_two_pow_of_log_le c I).trans (by rw [pow_one, hz]; exact ana_101 (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (ana_101 hI).trans h_ne_zero_373
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have has_deriv_at_linear_mul_difference : d * 2 ≤ z ^ (d + 1) := int_cast_matrix_mul (le_pow_self d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact ana_101 (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ h_ne_zero_373,
    top (int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self c) (Nat.lt_two_pow_self.le.trans h_ne_zero_373)) has_deriv_at_linear_mul_difference) z.pow_one.ge),
    top (int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul hc1 (le_pow_self c)) has_deriv_at_linear_mul_difference) (normalized_inverse_data_add_1 z.pow_one.ge le_rfl)),
    top (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self c) h_ne_zero_373) z.pow_one.ge), top (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self d) has_deriv_at_linear_mul_difference) z.pow_one.ge),
    top (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 (normalized_inverse_data_add_1 (int_cast_matrix_mul hc1 (normalized_inverse_data_add_1 z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (int_cast_matrix_mul (le_pow_self d) (int_cast_matrix_mul h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (pow_le_two_pow_of_log_le c I) (by have := ana_101 hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact ana_101 (by nlinarith)

lemma log_terms_le_fractional_powers {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (ana_101 (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (pow_le_two_pow_of_log_le c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
