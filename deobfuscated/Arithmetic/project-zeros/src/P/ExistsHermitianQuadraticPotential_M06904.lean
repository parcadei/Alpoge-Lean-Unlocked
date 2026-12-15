module
public import P.ExistsBoundedProjectiveScaling_M83858
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.LogarithmicFilterBounds

private lemma cartan_matrix_a_pos_def (v : Fin 3) : 0 < A v := by
  fin_cases v <;> simp [A]

private lemma projective_scaling_pos (v : Fin 3) : 0 < exists_bounded_projective_scaling v := by
  fin_cases v <;> simp [exists_bounded_projective_scaling, A] <;> norm_num

private lemma det_apply_eq_det_map : det = 4 / 125 := by
  simp only [det, residue_polynomial_constant, extract_matrix_block, residue_bound]; norm_num

private lemma det_im_pos : 0 < det := by
  rw [det_apply_eq_det_map]; norm_num

private lemma lambda_pos_1 (v : Fin 3) : 0 < la v :=
  Real.sqrt_pos.mpr (mul_pos (projective_scaling_pos v) (cartan_matrix_a_pos_def v))

private lemma lambda_sq_1 (v : Fin 3) : la v ^ 2 = exists_bounded_projective_scaling v * A v :=
  Real.sq_sqrt (mul_pos (projective_scaling_pos v) (cartan_matrix_a_pos_def v)).le

private lemma sum_three_weights_eq_one : A 0 + A 1 + A 2 = 1 := by
  simp [A]; norm_num

private lemma sum_log_eq_twice_log_sqrt_det :
    Real.log (A 0) + Real.log (A 1) + Real.log (A 2) = 2 * Real.log (Real.sqrt det) := by
  have h : A 0 * A 1 * A 2 = det := by rw [det_apply_eq_det_map]; simp [A]; norm_num
  rw [Real.log_sqrt det_im_pos.le, ← h, Real.log_mul (mul_pos (cartan_matrix_a_pos_def 0) (cartan_matrix_a_pos_def 1)).ne' (cartan_matrix_a_pos_def 2).ne',
    Real.log_mul (cartan_matrix_a_pos_def 0).ne' (cartan_matrix_a_pos_def 1).ne']
  ring

private lemma log_diagonal_scale_eq (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    Real.log (sd r v l) = Real.log ((r.choose l : ℕ) : ℝ) / 2 +
      ((r : ℝ) - 2 * ((l : ℕ) : ℝ)) * Real.log (la v) + ((l : ℕ) : ℝ) * Real.log (Real.sqrt det) := by
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have hc : (0 : ℝ) < ((r.choose l : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hla := lambda_pos_1 v
  have hd : 0 < Real.sqrt det := Real.sqrt_pos.mpr det_im_pos
  unfold sd
  rw [Real.log_mul (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'))
      (pow_ne_zero _ (div_pos hd hla).ne'),
    Real.log_mul (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'), Real.log_pow, Real.log_pow,
    Real.log_div hd.ne' hla.ne', Real.log_sqrt hc.le, Nat.cast_sub hl]
  ring

private lemma exists_hermitian_quadratic_potential (n : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range n, (a + b * (i : ℝ) + c * (i : ℝ) ^ 2) =
      a * n + b * (n * (n - 1) / 2) + c * (n * (n - 1) * (2 * n - 1) / 6) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_quadratic_range (r : ℕ) (a b c : ℝ) :
    ∑ l : Fin (r + 1), (a + b * ((l : ℕ) : ℝ) + c * ((l : ℕ) : ℝ) ^ 2) =
      a * (r + 1) + b * ((r + 1) * r / 2) + c * ((r + 1) * r * (2 * r + 1) / 6) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => a + b * (i : ℝ) + c * (i : ℝ) ^ 2) (r + 1), exists_hermitian_quadratic_potential]
  push_cast; ring

private lemma log_binomial_det_bound (r : ℕ) (v : Fin 3) :
    ∑ l, Real.log (sd r v l) = (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 +
      ((r + 1) * r / 2) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), Real.log (sd r v l) = (1 / 2) * Real.log ((r.choose l : ℕ) : ℝ) +
      ((r : ℝ) + (-2) * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + 1 * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [log_diagonal_scale_eq]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_quadratic_range, sum_quadratic_range]
  ring

private lemma sum_weighted_log_choose (r : ℕ) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 := by
  have h1 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r : ℝ) - (i : ℝ)) * Real.log ((r.choose i : ℕ) : ℝ))
        (r + 1),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) * Real.log ((r.choose i : ℕ) : ℝ)) (r + 1),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [show r + 1 - 1 - j = r - j by omega]
    rw [Nat.choose_symm hj', Nat.cast_sub hj']
    ring
  have h2 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) +
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * ∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  linarith

private lemma local_log_choose_expansion (r : ℕ) (v : Fin 3) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r + 2) / 6) * Real.log (la v) +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      (1 / 2) * (((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ)) +
      ((r : ℝ) ^ 2 + (-3 * (r : ℝ)) * ((l : ℕ) : ℝ) + 2 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + (r : ℝ) * ((l : ℕ) : ℝ) + (-1) * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [log_diagonal_scale_eq]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_quadratic_range, sum_quadratic_range, sum_weighted_log_choose]
  ring

private lemma log_sq_div_sqrt_det (v : Fin 3) :
    Real.log (la v ^ 2 / Real.sqrt det) = 2 * Real.log (la v) - Real.log (Real.sqrt det) := by
  rw [Real.log_div (pow_ne_zero _ (lambda_pos_1 v).ne') (Real.sqrt_pos.mpr det_im_pos).ne', Real.log_pow]
  push_cast; ring

theorem sum_log_diagonal_scale_independent (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) := by
  rw [log_binomial_det_bound, log_binomial_det_bound]

theorem sum_log_local_scale : ∑ v, exists_bounded_projective_scaling v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = recursive_weight_bound := by
  have e : ∀ v : Fin 3, Real.log (la v ^ 2 / Real.sqrt det) =
      Real.log (exists_bounded_projective_scaling v) + Real.log (A v) - Real.log (Real.sqrt det) := by
    intro v
    rw [Real.log_div (pow_ne_zero _ (lambda_pos_1 v).ne') (Real.sqrt_pos.mpr det_im_pos).ne', lambda_sq_1,
      Real.log_mul (projective_scaling_pos v).ne' (cartan_matrix_a_pos_def v).ne']
  simp only [e]
  unfold recursive_weight_bound
  simp only [Fin.sum_univ_three, exists_bounded_projective_scaling]
  linear_combination (1 / 2 : ℝ) * sum_log_eq_twice_log_sqrt_det + (Real.log (Real.sqrt det) / 2) * sum_three_weights_eq_one

theorem weighted_log_sum_bound_2 (r : ℕ) (v' : Fin 3) :
    ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (rational_matrix_point_condition r : ℝ) * recursive_weight_bound := by
  have hN : (rational_matrix_point_condition r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
    unfold rational_matrix_point_condition
    induction r with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ', Nat.cast_add, ih]
      have h2 : ((n + 2).choose 2 : ℝ) = (n + 2) * (n + 1) / 2 := by
        rw [Nat.cast_choose_two ℝ]; push_cast; ring
      rw [h2]; push_cast; ring
  have hS : exists_bounded_projective_scaling 0 + exists_bounded_projective_scaling 1 + exists_bounded_projective_scaling 2 = 2 := by
    simp only [exists_bounded_projective_scaling]; linear_combination (-1 : ℝ) * sum_three_weights_eq_one
  simp only [local_log_choose_expansion, log_binomial_det_bound, ← sum_log_local_scale, log_sq_div_sqrt_det, Fin.sum_univ_three, hN]
  linear_combination
    (r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) +
      (r * (r + 1) * (r + 2) / 6) * Real.log (Real.sqrt det) / 2) * hS

end ExtendedRiemannHypothesis_1.Filter.LogarithmicFilterBounds
