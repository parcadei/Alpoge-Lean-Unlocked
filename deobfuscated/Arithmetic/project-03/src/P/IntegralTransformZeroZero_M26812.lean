module
public import P.PosDefTransform_M00911
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace w_arith.AnalyticHypotheses

open Matrix

variable {g : ℕ}

def bordered_matrix (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (vecCons (vecCons 1 s) fun i => vecCons 0 (W i))

@[simp] private theorem block_matrix_zero_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    bordered_matrix s W 0 0 = 1 := by simp [bordered_matrix]

@[simp] private theorem bordered_matrix_zero_succ_1 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    bordered_matrix s W 0 j.succ = s j := by simp [bordered_matrix]

@[simp] private theorem block_matrix_succ_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) :
    bordered_matrix s W i.succ 0 = 0 := by simp [bordered_matrix]

@[simp] private theorem bordered_matrix_succ_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i j : Fin g) :
    bordered_matrix s W i.succ j.succ = W i j := by simp [bordered_matrix]

theorem det_block_matrix (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (bordered_matrix s W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [block_matrix_succ_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    block_matrix_zero_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem integral_transform_zero_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : integral_matrix_transform (bordered_matrix s W) Y 0 0 = Y 0 0 := by
  simp [integral_matrix_transform, mul_apply, Fin.sum_univ_succ]

private theorem integral_transform_zero_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (j : Fin g) :
    integral_matrix_transform (bordered_matrix s W) Y 0 j.succ = Y 0 0 * s j + ∑ i, Y 0 i.succ * W i j := by
  simp [integral_matrix_transform, mul_apply, Fin.sum_univ_succ]

private theorem transform_succ_zero (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i : Fin g) :
    integral_matrix_transform (bordered_matrix s W) Y i.succ 0 = s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0 := by
  simp [integral_matrix_transform, mul_apply, Fin.sum_univ_succ]

private theorem transform_succ_succ (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i j : Fin g) :
    integral_matrix_transform (bordered_matrix s W) Y i.succ j.succ = (s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0) * s j +
      ∑ m, (s i * Y 0 m.succ + ∑ k, (W k i : ℝ) * Y k.succ m.succ) * W m j := by
  simp [integral_matrix_transform, mul_apply, Fin.sum_univ_succ]

private theorem schur_complement_expansion {y a b : ℝ} (hy : y ≠ 0) (r u v : Fin g → ℝ) (T : Matrix (Fin g) (Fin g) ℝ) :
    (a * y + ∑ k, u k * r k) * b + ∑ m, (a * r m + ∑ k, u k * T k m) * v m -
        (a * y + ∑ k, u k * r k) * (y * b + ∑ m, r m * v m) / y =
      ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m := by
  have h1 : ∑ m, (a * r m + ∑ k, u k * T k m) * v m =
      a * ∑ m, r m * v m + ∑ m, (∑ k, u k * T k m) * v m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have combine_arithmetic_bounds : ∀ m, ∑ k, u k * (T k m - r k * r m / y) = ∑ k, u k * T k m - (∑ k, u k * r k) * r m / y :=
    fun m => by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m =
      ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) * (∑ m, r m * v m) / y := by
    simp only [combine_arithmetic_bounds]
    calc ∑ m, ((∑ k, u k * T k m) - (∑ k, u k * r k) * r m / y) * v m
        = ∑ m, ((∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * (r m * v m)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * ∑ m, r m * v m := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by ring
  rw [h1, h2]
  field_simp
  ring

theorem exists_unimodular_block_transform {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.IsSymm) (h0 : 0 < Y 0 0)
    (W : Matrix (Fin g) (Fin g) ℤ) (hW : IsUnit W.det) :
    ∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ (∀ i, V i 0 = if i = 0 then 1 else 0) ∧
      integral_matrix_transform V Y 0 0 = Y 0 0 ∧ (∀ j : Fin g, |integral_matrix_transform V Y 0 j.succ| ≤ Y 0 0 / 2) ∧
        pos_def_transform (integral_matrix_transform V Y) = integral_matrix_transform W (pos_def_transform Y) := by
  have hr : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => hY.apply 0 k.succ
  refine ⟨bordered_matrix (fun j => -round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) W, ?_, ?_,
    integral_transform_zero_zero _ _ _, fun j => ?_, ?_⟩
  · rw [det_block_matrix]
    exact hW
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · rw [integral_transform_zero_succ]
    have h := abs_sub_round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)
    have he : Y 0 0 * ((-round ((∑ i, Y 0 i.succ * W i j) / Y 0 0) : ℤ) : ℝ) + ∑ i, Y 0 i.succ * W i j =
        Y 0 0 * ((∑ i, Y 0 i.succ * W i j) / Y 0 0 - round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) := by
      push_cast
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos h0]
    nlinarith
  · ext i j
    simp only [pos_def_transform, of_apply, transform_succ_succ, transform_succ_zero,
      integral_transform_zero_succ, integral_transform_zero_zero, hr]
    refine (schur_complement_expansion h0.ne' (fun k => Y 0 k.succ) (fun k => (W k i : ℝ)) (fun m => (W m j : ℝ))
      (of fun k m => Y k.succ m.succ)).trans ?_
    simp [integral_matrix_transform, mul_apply]

end w_arith.AnalyticHypotheses
