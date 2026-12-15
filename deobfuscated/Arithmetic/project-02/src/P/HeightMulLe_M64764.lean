module
public import Mathlib
public import P.EtaleSolution_M71087

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

theorem real_cast_finrank_rat_pos : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) real_cast_finrank_rat_pos.le

@[simp] theorem height_zero : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem height_singleton_le : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem height_neg (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem height_axioms_inv (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) real_cast_finrank_rat_pos.le

theorem ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := real_cast_finrank_rat_pos (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem height_div_le_2 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using height_mul_le_2 x y⁻¹

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem hei_105 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) real_cast_finrank_rat_pos.le

theorem hei_108 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := real_cast_finrank_rat_pos (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem ht_nat_cast_le_log (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := hei_108 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end w_arith.scalar_extension_condition_1
