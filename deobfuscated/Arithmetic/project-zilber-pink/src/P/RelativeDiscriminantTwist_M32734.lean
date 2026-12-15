import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.DedekindZetaParameters_M70521
import P.WeightedSeriesTerm_M01456

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma lseries_scale_conductor (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q A : ℝ)
    (hF : Core.dirichlet_series_bound F c m a b Q) (hA : 0 < A) (h_le_4957 : 1 ≤ Q * A) :
    Core.dirichlet_series_bound (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) c m a b (Q * A) := by
  obtain ⟨hdiff, ⟨C, hC⟩, house_zero_2, hQ, h_loc_16179, exh_100⟩ := hF
  have hE : ∀ s : ℂ, ((A : ℝ) : ℂ) ^ (s / 2) = Complex.exp ((Real.log A : ℂ) * (s / 2)) := by
    intro s
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hA.ne'), Complex.ofReal_log hA.le]
  have h_loc_24996 : (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) =
      (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) := by
    funext s; rw [hE]
  rw [h_loc_24996]
  have h_le_3797 : ∀ x : ℂ, HasDerivAt (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2)))
      (Complex.exp ((Real.log A : ℂ) * (x / 2)) * ((Real.log A : ℂ) * (1 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => (Real.log A : ℂ) * (s / 2)) ((Real.log A : ℂ) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).const_mul _
    exact h1.cexp
  have h_diff_35 : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) :=
    fun x => (h_le_3797 x).differentiableAt
  have analytic_geometry : 0 ≤ C := by
    have h := hC 0
    have h2 : 0 ≤ C * Real.exp (C * ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ)) := le_trans (norm_nonneg _) h
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  refine ⟨hdiff.mul h_diff_35, ?_, ?_, h_le_4957, h_loc_16179, ?_⟩
  · set L := |Real.log A| with h_loc_21268
    have h_lt_325 : 0 ≤ L := abs_nonneg _
    refine ⟨(C + L + 1) * Real.exp L, fun s => ?_⟩
    set t := ‖s‖ ^ (3 / 2 : ℝ) with h_arg_10601
    have exc_101 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have hst : ‖s‖ ≤ 1 + t := by
      rcases le_or_gt ‖s‖ 1 with h | h
      · linarith
      · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
        rw [Real.rpow_one] at this
        linarith
    have h_loc_1323 : ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖ ≤ Real.exp L * Real.exp (L * t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have twisted_real_part_cosine_bound : ((Real.log A : ℂ) * (s / 2)).re = Real.log A * (s.re / 2) := by
        simp [Complex.mul_re, Complex.div_re]
      rw [twisted_real_part_cosine_bound]
      have h1 : Real.log A * (s.re / 2) ≤ L * ‖s‖ := by
        have h2 : |Real.log A * (s.re / 2)| ≤ L * ‖s‖ := by
          rw [abs_mul, h_loc_21268]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div]
          have := Complex.abs_re_le_norm s
          have h_loc_5346 : |(2 : ℝ)| = 2 := by norm_num
          rw [h_loc_5346]
          linarith [norm_nonneg s]
        exact le_trans (le_abs_self _) h2
      have h3 : L * ‖s‖ ≤ L * (1 + t) := mul_le_mul_of_nonneg_left hst h_lt_325
      nlinarith
    have hFn := hC s
    rw [norm_mul]
    have h_loc_6165 : 1 ≤ Real.exp L := Real.one_le_exp h_lt_325
    have hK1 : C ≤ (C + L + 1) * Real.exp L := by nlinarith
    have hK2 : C + L ≤ (C + L + 1) * Real.exp L := by nlinarith
    calc ‖F s‖ * ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖
        ≤ (C * Real.exp (C * t)) * (Real.exp L * Real.exp (L * t)) :=
          mul_le_mul hFn h_loc_1323 (norm_nonneg _) (mul_nonneg analytic_geometry (Real.exp_pos _).le)
      _ = (C * Real.exp L) * Real.exp ((C + L) * t) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ ((C + L + 1) * Real.exp L) * Real.exp (((C + L + 1) * Real.exp L) * t) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2 exc_101)
  · intro s hs
    apply house_zero_2 s
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro s hs
    have hFs : F s ≠ 0 := by
      intro h
      have := house_zero_2 s h
      linarith
    have h_loc_19345 : (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) =
        F * (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) := rfl
    rw [h_loc_19345, logDeriv_mul (f := F) (g := fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) s hFs
      (Complex.exp_ne_zero _) (hdiff s) (h_diff_35 s), exh_100 s hs, logDeriv_apply, (h_le_3797 s).deriv]
    have h_ne_zero_368 : Q ≠ 0 := by linarith
    unfold Core.weighted_series_term_1
    rw [Real.log_mul h_ne_zero_368 hA.ne']
    field_simp [Complex.exp_ne_zero]
    push_cast
    ring

theorem relative_discriminant_twist (hL : Statement_3) (hFE : dirichlet_series_condition) (hO : completed_function_growth_condition) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] :
    Core.dirichlet_series_bound
      (fun s => DedekindSeries.column_minor_polynomial hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
      (fun n => (DedekindSeries.number_field_von_mangoldt K n : ℂ)) 1 (nrRealPlaces K + nrComplexPlaces K)
      (nrComplexPlaces K) |(discr L : ℝ)| := by
  have hK0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have h_lt_325 : (discr L : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have h_loc_13761 : 0 < |(discr K : ℝ)| := abs_pos.mpr hK0
  have h_loc_11313 : 0 < |(discr L : ℝ)| := abs_pos.mpr h_lt_325
  have h_le_4957 : |(discr K : ℝ)| * (|(discr L : ℝ)| / |(discr K : ℝ)|) = |(discr L : ℝ)| := by
    field_simp
  have coefficient_norm_4 : 1 ≤ |(discr L : ℝ)| := by
    have h : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h2 : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h
  have key := lseries_scale_conductor _ _ _ _ _ _ _
    (DedekindSeries.dedekind_zeta_parameters hL hFE hO K) (div_pos h_loc_11313 h_loc_13761) (by rw [h_le_4957]; exact coefficient_norm_4)
  rw [h_le_4957] at key
  exact key

end

end is_admissible_shift
end Deduction_1
