import P.IntegerInvariantNonneg_M95934
import P.LogNormSpanFormula_M17749

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open NumberField Module _root_.AbcStatement_1

theorem denominator_and_place_height_bounds {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * ht x := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  replace hx : (a : K) / b = x := hx
  subst hx
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨B, hB⟩ : Ideal.span {a, b} ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (by simp)))
  have hnorm : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B = (Algebra.norm ℤ b).natAbs := by
    rw [← map_mul, ← hB, Ideal.absNorm_span_singleton]
  have eva_108 : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B ≠ 0 := by
    rw [hnorm, Int.natAbs_ne_zero]; exact Algebra.norm_ne_zero_iff.mpr analytic_polynomial_condition_of_special_linear
  obtain ⟨hI0, hB0⟩ := mul_ne_zero_iff.mp eva_108
  have exh_100 : ExplicitBounds_1.NumberFieldIdeals_2.log_residue_norm b =
      Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [ExplicitBounds_1.NumberFieldIdeals_2.log_residue_norm, ← Int.cast_abs, ← Nat.cast_natAbs, ← hnorm, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
  have h_loc_19600 := ExplicitBounds_1.NumberFieldIdeals_2.log_norm_span_formula K a b analytic_polynomial_condition_of_special_linear
  have h_loc_5629 : ∀ w : InfinitePlace K, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
    fun w => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => h_loc_5629 w
  have hle_127 := Real.log_natCast_nonneg (Ideal.absNorm B)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, ?_, fun w => ?_⟩
  ·
    have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have h_le_7069 : (b : K) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear
    have e : (y : K) * b = Ideal.absNorm B * a := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hy
    rw [mul_div_assoc', eq_div_iff h_le_7069, e]
  · linarith
  · calc Real.log (max 1 (w ((a : K) / b)))
        ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
          le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
          Finset.single_le_sum (fun v _ => h_loc_5629 v) (Finset.mem_univ w)
      _ ≤ _ := by linarith

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
