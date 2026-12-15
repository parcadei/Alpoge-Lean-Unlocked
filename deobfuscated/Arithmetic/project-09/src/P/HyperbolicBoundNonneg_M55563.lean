import P.Space_M11240

noncomputable section

namespace w_arith.Hyperbolic_1.ContinuousFiniteSums

open w_arith.Hyperbolic_1

variable {N : ℕ}

theorem hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate; positivity

theorem quadratic_value_smul_eq_sq_mul (c : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (c • y) = ‖c‖ ^ 2 * exists_bounded_radical_certificate y := by
  unfold exists_bounded_radical_certificate; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem radical_certificate_sub_le (a b : Space_1 N) : exists_bounded_radical_certificate (a - b) ≤ 2 * exists_bounded_radical_certificate a + 2 * exists_bounded_radical_certificate b := by
  unfold exists_bounded_radical_certificate; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem norm_dot_le_sum_squares (a b : Space_1 N) : ‖star a ⬝ᵥ b‖ ≤ exists_bounded_radical_certificate a + exists_bounded_radical_certificate b := by
  unfold exists_bounded_radical_certificate dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem sum_sq_le_card_mul_norm_bound {M : ℝ} {v : Space_1 N} (h : ‖v‖ ≤ M) : exists_bounded_radical_certificate v ≤ N * M ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem norm_sq_sub_smul (a b : Space_1 N) (c : ℂ) :
    exists_bounded_radical_certificate (a - c • b) = exists_bounded_radical_certificate a + ‖c‖ ^ 2 * exists_bounded_radical_certificate b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold exists_bounded_radical_certificate dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem norm_coord_sq_le_energy (v : Space_1 N) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have h0 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt h0

theorem continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem radical_ne_zero_1 {v : Space_1 N} (wed_100 : v ≠ 0) : exists_bounded_radical_certificate v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp wed_100
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end w_arith.Hyperbolic_1.ContinuousFiniteSums
