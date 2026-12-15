import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.MatrixOperatorBounds

private lemma quadratic_weight_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : mem_weight_subgroup_of_block_diagonal f y (t • v) = t ^ 2 * mem_weight_subgroup_of_block_diagonal f y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma local_weight_nonnegative {n : ℕ} {c : ℝ} (hc : 0 < c) {f : Space_1 n → ℝ}
    {y : Space_1 n} (hd : local_function_bound c f y) (v : Space_1 n) : 0 ≤ mem_weight_subgroup_of_block_diagonal f y v := by
  by_contra hneg
  push Not at hneg
  set L := mem_weight_subgroup_of_block_diagonal f y v with h_loc_21268
  have wed_100 : v ≠ 0 := by
    rintro rfl
    simp [L, mem_weight_subgroup_of_block_diagonal] at hneg
  obtain ⟨j₀, degree_budget⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact wed_100 (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, mem_weight_subgroup_of_block_diagonal f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with h_arg_1638
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have adj_101 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have height_pair_one : t ^ 2 = T := Real.sq_sqrt adj_101
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have dif_105 : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, mem_weight_subgroup_of_block_diagonal f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, quadratic_weight_smul]
  have h_loc_15676 : 1 < c * ‖M.det‖ ^ 2 := by
    rw [dif_105, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, height_pair_one, ← h_arg_1638]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have has_independent_restrictions := hd M h_loc_15676
  rw [hsum, height_pair_one] at has_independent_restrictions
  have h_mem_1944 : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem admissible_weight_of_positive_bound (hP : analytic_derivative_condition_16) {n : ℕ} {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ} {c : ℝ}
    (h_mem_2487 : IsOpen Ω) (hw : analytic_weight_condition_2 Ω w) (hc : 0 < c) (hd : weight_domain_condition Ω c w) : admissible_weight_1 Ω w := by
  refine (hP n Ω w h_mem_2487 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact local_weight_nonnegative hc (hd y hy ψ hψ hmax) v

end w_arith.Hyperbolic_1.MatrixOperatorBounds
