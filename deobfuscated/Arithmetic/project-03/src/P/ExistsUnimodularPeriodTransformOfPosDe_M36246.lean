module
public import P.DiagonalTransformEqQuadraticForm_M14810
public import P.IntegralTransformZeroZero_M26812
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace w_arith.AnalyticHypotheses

open Matrix

private theorem integral_matrix_transform_apply_1 {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    integral_matrix_transform U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [integral_matrix_transform, mul_apply]

theorem pos_def_integral_matrix_transform {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (integral_matrix_transform U Y).PosDef := by
  have dif_105 : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have eva_108 : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [dif_105]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold w_arith.AnalyticHypotheses.integral_matrix_transform
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero eva_108)

private theorem transform_swap_diagonal {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    integral_matrix_transform (M * (Equiv.swap a b).permMatrix ℤ) Y a a = integral_matrix_transform M Y b b := by
  rw [integral_matrix_transform_mul, integral_matrix_transform_apply_1]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem exists_unimodular_period_transform_of_pos_def {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ real_period_matrix_condition (integral_matrix_transform U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, stable_subspace_of_commuting_span⟩ := unimodular_diagonal_minimum hY 0
    have h_loc_480 : (integral_matrix_transform U₁ Y).PosDef := pos_def_integral_matrix_transform hY hU₁
    obtain ⟨W, hW, h_arg_5363⟩ := ih (x_loc_14.pos_def_transform h_loc_480)
    have h0 : 0 < integral_matrix_transform U₁ Y 0 0 := h_loc_480.diag_pos
    obtain ⟨V, hV, -, h_arg_12838, h_arg_2854, h_arg_6941⟩ := exists_unimodular_block_transform h_loc_480.isHermitian.isSymm h0 W hW
    have hUV : integral_matrix_transform (U₁ * V) Y = integral_matrix_transform V (integral_matrix_transform U₁ Y) := integral_matrix_transform_mul _ _ _
    have h_loc_1239 : (integral_matrix_transform V (integral_matrix_transform U₁ Y)).PosDef := pos_def_integral_matrix_transform h_loc_480 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine real_period_matrix_condition.matrix_condition_of_diagonal_le h_loc_1239.isHermitian.isSymm (h_arg_12838 ▸ h0) (h_arg_6941 ▸ h_arg_5363)
      (fun j => by rw [h_arg_12838]; exact h_arg_2854 j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := stable_subspace_of_commuting_span _ hP
    rw [transform_swap_diagonal, hUV] at hswap
    have hsym := h_loc_1239.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := h_arg_2854 ⟨0, hg⟩
    have hst : pos_def_transform (integral_matrix_transform V (integral_matrix_transform U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        integral_matrix_transform V (integral_matrix_transform U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          integral_matrix_transform V (integral_matrix_transform U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * integral_matrix_transform V (integral_matrix_transform U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            integral_matrix_transform V (integral_matrix_transform U₁ Y) 0 0 := rfl
    rw [hst, h_arg_12838]
    rw [hsym] at hst ⊢
    set a := integral_matrix_transform U₁ Y 0 0
    set t := integral_matrix_transform V (integral_matrix_transform U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have h_loc_16547 : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end w_arith.AnalyticHypotheses
