module
public import Q.ReindexBoundedFamily_M51274
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace FiniteModularCombinatorics
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def exists_combined_theta_data (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma modular_pairing_add_left (x x' y : modular_matrix_space n) : modular_matrix_1 K n (x + x') y = modular_matrix_1 K n x y * modular_matrix_1 K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [modular_matrix_1, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma modular_matrix_symm (x y : modular_matrix_space n) : modular_matrix_1 K n x y = modular_matrix_1 K n y x := by simp only [modular_matrix_1, mul_comm]
lemma modular_pairing_add_right (x y y' : modular_matrix_space n) : modular_matrix_1 K n x (y + y') = modular_matrix_1 K n x y * modular_matrix_1 K n x y' := by
  simp only [modular_matrix_symm x, modular_pairing_add_left]
lemma exists_theta_matrix_parameter (x y : modular_matrix_space n) : ∃ b, modular_matrix_1 K n x y = exists_combined_theta_data K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma modular_pairing_mul_self (x y : modular_matrix_space n) : modular_matrix_1 K n x y * modular_matrix_1 K n x y = 1 := by
  obtain ⟨b, h⟩ := exists_theta_matrix_parameter (K := K) x y; cases b <;> simp [h, exists_combined_theta_data]
lemma modular_matrix_orthogonality (h2 : (2:K) ≠ 0) (x y : modular_matrix_space n) :
    ∑ t, (2 ^ n)⁻¹ * modular_matrix_1 K n x t * modular_matrix_1 K n t y = algebraic_independent_of_adjoin_eq_top (x = y) := by
  simp only [mul_assoc, ← mul_sum, modular_matrix_symm _ y]
  by_cases h : x = y
  · simp [h, modular_pairing_mul_self, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : modular_matrix_1 K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [modular_matrix_1, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => modular_matrix_1 K n (x + y) t
  simp only [Equiv.coe_addRight, modular_pairing_add_right, e, ← sum_mul] at this
  simp only [← modular_pairing_add_left, h, false_indicator_eq_zero]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, modular_matrix_1 K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end FiniteModularCombinatorics
