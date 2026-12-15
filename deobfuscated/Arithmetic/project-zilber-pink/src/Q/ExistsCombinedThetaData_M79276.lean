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
  simp only [modular_matrix_1, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma modular_matrix_symm (x y : modular_matrix_space n) : modular_matrix_1 K n x y = modular_matrix_1 K n y x := by
  simp only [modular_matrix_1, mul_comm]
lemma modular_pairing_add_right (x y y' : modular_matrix_space n) : modular_matrix_1 K n x (y + y') = modular_matrix_1 K n x y * modular_matrix_1 K n x y' := by
  rw [modular_matrix_symm, modular_pairing_add_left, modular_matrix_symm y, modular_matrix_symm y']
lemma exists_theta_matrix_parameter (x y : modular_matrix_space n) : ∃ b, modular_matrix_1 K n x y = exists_combined_theta_data K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma modular_pairing_mul_self (x y : modular_matrix_space n) : modular_matrix_1 K n x y * modular_matrix_1 K n x y = 1 := by
  simp only [modular_matrix_1, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma modular_matrix_orthogonality (h2 : (2:K) ≠ 0) (x y : modular_matrix_space n) :
    ∑ t, (2 ^ n)⁻¹ * modular_matrix_1 K n x t * modular_matrix_1 K n t y = algebraic_independent_of_adjoin_eq_top (x = y) := by
  simp only [mul_assoc, modular_matrix_symm _ y, ← modular_pairing_add_left, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [modular_pairing_add_left, modular_pairing_mul_self, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : modular_matrix_1 K n (x + y) (Pi.single i 1) = -1 := by
    simp [modular_matrix_1, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : modular_matrix_space n)) (modular_matrix_1 K n (x + y))
  simp only [Equiv.coe_addRight, modular_pairing_add_right, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, modular_matrix_1 K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, algebraic_independent_of_adjoin_eq_top, hxy]

end FiniteModularCombinatorics
