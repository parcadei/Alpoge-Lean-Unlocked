import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n}

theorem BlockMatrixModel.ScaleSeparationBounds_1.exceptional_integer_bounds (hN : K.ScaleSeparationBounds_1) (I : K.C) : 0 ≤ K.exists_common_exceptional_integer I ∧ K.exists_common_exceptional_integer I ≤ K.x := by
  unfold BlockMatrixModel.exists_common_exceptional_integer
  split_ifs
  exacts [⟨le_rfl, hN.bounded_complexity_polynomial_locus.2.2.2.2.2⟩, ⟨hN.bounded_complexity_polynomial_locus.2.2.2.2.2, le_rfl⟩]

theorem BlockMatrixModel.ScaleSeparationBounds_1.add_le_sub_theta_sq (hN : K.ScaleSeparationBounds_1) (t : ℝ) (I : K.C) : K.log_terms_le_fractional_powers t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I := by
  unfold BlockMatrixModel.log_terms_le_fractional_powers
  split_ifs
  · exact le_rfl
  · linarith [(hN.exceptional_integer_bounds I).2, hN.flat.2, hN.scale_j_pos, div_pos hN.scale_j_pos (hN.prime_pow_pos 12)]

theorem BlockMatrixModel.ScaleSeparationBounds_1.int_eq_zero_of_exp_bound (hN : K.ScaleSeparationBounds_1) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.log_terms_le_fractional_powers t I))) : z = 0 := by
  have blo_104 : 100 ≤ K.J := by
    have h := hN.scaled_div_pow_le hN.scale_j_pos.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.bounded_complexity_polynomial_locus.1, hN.bounded_complexity_polynomial_locus.2.1, hN.bounded_complexity_polynomial_locus.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.log_terms_le_fractional_powers t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, BlockMatrixModel.log_terms_le_fractional_powers, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem prime_power_window_of_ne {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.ScaleSeparationBounds_1)
    (hR : ScaledRoundingBounds K dep τ) {R : finite_matrix_family_condition K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Num_100 R q m) {l : ι}
    (h : top K τ l ≠ commute_or_bounded_common_multiple K τ l) : (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.bounded_complexity_polynomial_locus.1])) (Nat.cast_nonneg _)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
