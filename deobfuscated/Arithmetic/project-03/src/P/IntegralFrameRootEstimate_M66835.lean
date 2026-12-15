import P.ExistsPolynomialRelationOnCone_M84876
import P.HasDerivAtAffineLine_M71594

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {K : ℕ} {p : (ν → ℝ) → ℂ}

omit [DecidableEq ν] in
private theorem UniformSectionFrameBounds.integral_frame_root_estimate (k : UniformSectionFrameBounds 0 Ω) (x : ν → ℝ) : x = 0 := by
  have h := k x
  rw [Nat.cast_zero, zero_mul] at h
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h) (sq_nonneg _))

omit [DecidableEq ν] in
private theorem UniformSectionFrameBounds.period_quadratic_value_nonneg (k : UniformSectionFrameBounds K Ω) (x : ν → ℝ) : 0 ≤ period_quadratic_value Ω x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [k.integral_frame_root_estimate x]
    simp [period_quadratic_value]
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (mul_nonneg_iff_of_pos_left hK').1 ((Finset.sum_nonneg fun i _ => sq_nonneg (x i)).trans (k x))

omit [DecidableEq ν] in
theorem UniformSectionFrameBounds.period_gaussian_decay_bound (k : UniformSectionFrameBounds K Ω) (hp : analytic_weight_condition_2 p) (s x : ν → ℝ) : ‖p x * theta_phase_1 Ω s x‖ ≤
    3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * period_quadratic_value Ω x)) * Real.exp (-∑ i, |x i|) := by
  have hq := k.period_quadratic_value_nonneg x
  have h1 : 2 * ∑ i, |x i| ≤ period_quadratic_value Ω x + (K * Fintype.card ν : ℕ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : x = 0 := k.integral_frame_root_estimate x
      subst h0
      simpa using hq
    · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : K * (2 * ∑ i, |x i|) ≤ ∑ i, (x i ^ 2 + (K : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i| - K), sq_abs (x i)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      refine le_of_mul_le_mul_left ?_ hK'
      push_cast
      nlinarith [k x]
  have h3 : Real.exp (K * Fintype.card ν : ℕ) ≤ 3 ^ (K * Fintype.card ν) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ‖p x * theta_phase_1 Ω s x‖ ≤ Real.exp (∑ i, |x i|) * Real.exp (-(Real.pi * period_quadratic_value Ω x)) := by
        rw [norm_mul, norm_theta_phase]
        exact mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le
    _ ≤ Real.exp (K * Fintype.card ν : ℕ) * Real.exp (-(Real.pi / 2 * period_quadratic_value Ω x)) * Real.exp (-∑ i, |x i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hq]
    _ ≤ _ := by gcongr

omit [DecidableEq ν] in
theorem UniformSectionFrameBounds.summable_weighted_theta (k : UniformSectionFrameBounds K Ω) (hp : analytic_weight_condition_2 p) {N : ℕ} (hN : N ≠ 0) (s v : ν → ℝ) :
    Summable fun n : ν → ℤ => p (fun i => v i + N * n i) * theta_phase_1 Ω s fun i => v i + N * n i := by
  have hinj : Function.Injective fun n : ν → ℤ => fun i => (N : ℤ) * n i := fun n n' h =>
    funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (congrFun h i)
  have hs := ((summable_exp_neg_lattice_norm v).1.comp_injective hinj).mul_left (3 ^ (K * Fintype.card ν))
  refine Summable.of_norm_bounded hs fun n => (k.period_gaussian_decay_bound hp s _).trans ?_
  have h1 : Real.exp (-(Real.pi / 2 * period_quadratic_value Ω fun i => v i + N * n i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (k.period_quadratic_value_nonneg _)))
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (Real.exp_pos _).le

omit [DecidableEq ν] in
theorem plane_curve_coordinates_eq_tsum (a : V ν) (p : (ν → ℝ) → ℂ) :
    plane_curve_coordinates Ω a p = ∑' l : ν → ℤ, p (fun i => l i + a.1 i) * term Ω a l := by
  unfold plane_curve_coordinates period_matrix_sum
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun i => a.1 i + ((1 : ℕ) : ℝ) * l i) = fun i => l i + a.1 i := by
    funext i
    rw [Nat.cast_one, one_mul, add_comm]
  have e' : complex_of_rooted_direction_system (fun i => (l i : ℝ) + a.1 i) = exists_uniform_model_threshold a l := by
    funext i
    simp [complex_of_rooted_direction_system, exists_uniform_model_threshold]
  rw [e, mul_left_comm, theta_phase_1, term, ← ex_add, e']
  congr 2
  have e'' : (fun i => 2 * (l i : ℂ) + a.1 i) = (2 : ℂ) • exists_uniform_model_threshold a l - complex_of_rooted_direction_system a.1 := by
    funext i
    simp only [exists_uniform_model_threshold, complex_of_rooted_direction_system, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e'', sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ν] in
theorem glued_residue_eq_plane_coordinates (a : V ν) (j : Option ν) : exists_glued_residue_data Ω a j = plane_curve_coordinates Ω a fun x => j.elim 1 fun i => (x i : ℂ) := by
  rw [plane_curve_coordinates_eq_tsum, residue_coordinate_eq]
  refine tsum_congr fun l => ?_
  cases j <;> simp [exists_uniform_model_threshold]

omit [DecidableEq ν] in
theorem UniformSectionFrameBounds.norm_theta_summand_le (k : UniformSectionFrameBounds K Ω) (hp : analytic_weight_condition_2 p) (a : V ν) {m : ℝ}
    (hm : ∀ l : ν → ℤ, m ≤ period_quadratic_value Ω fun i => a.1 i + l i) :
    ‖plane_curve_coordinates Ω a p‖ ≤ 12 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) := by
  have h0 : ‖ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system a.2))‖ = 1 := by
    rw [norm_ex_2, complexify_dot_product_1]
    simp
  obtain ⟨hs, ht⟩ := summable_exp_neg_lattice_norm a.1
  set C : ℝ := 3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) with hC
  have hb : ‖period_matrix_sum 1 Ω a.2 a.1 p‖ ≤ C * ∑' l : ν → ℤ, Real.exp (-∑ i, |a.1 i + l i|) := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left C) fun l => ?_
    simp only [Nat.cast_one, one_mul]
    refine (k.period_gaussian_decay_bound hp _ _).trans ?_
    have := hm l
    rw [hC]
    gcongr
  have h4 : (4 : ℝ) ^ Fintype.card ν ≤ 4 ^ (K * Fintype.card ν) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : IsEmpty ν := ⟨fun i => one_ne_zero (congrFun (k.integral_frame_root_estimate 1) i)⟩
      simp
    · exact Nat.le_mul_of_pos_left _ hK
  rw [plane_curve_coordinates, norm_mul, h0, one_mul]
  calc _ ≤ C * 4 ^ (K * Fintype.card ν) := hb.trans (mul_le_mul_of_nonneg_left (ht.trans h4) (by positivity))
    _ = _ := by
      rw [hC, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
      ring

end NumberFieldEmbeddings_1
