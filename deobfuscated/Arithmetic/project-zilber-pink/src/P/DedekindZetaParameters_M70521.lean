import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.TendstoOfFlatValuationTransfer_M58045
import P.TwoLeAbsNormMaximalIdeal_M13335
import P.ReEqHalfOfZero_M21735
import P.ColumnMinorExpGrowth_M17939
import P.GammaComplexNeZero_M66970
import P.OfRealCpowConj_M81026

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindSeries

private lemma gamma_real_differentiable_at {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma log_deriv_gamma_complex {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have h_loc_24996 : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, h_loc_24996, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (gamma_real_differentiable_at hs)
    ((gamma_real_differentiable_at hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (gamma_real_differentiable_at hs1) hg
  rw [hc]
  simp

theorem dedekind_zeta_parameters (hL : Statement_3) (hFE : dirichlet_series_condition) (hO : completed_function_growth_condition) (K : Type) [Field K]
    [NumberField K] :
    Core.dirichlet_series_bound (column_minor_polynomial hFE K) (fun n ↦ (number_field_von_mangoldt K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨differentiable_column_minor_polynomial hFE K, column_minor_exp_growth hFE hO K, fun s h ↦ re_eq_half_of_zero hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (number_field_degree_bound_nonneg n)]
    refine (field_degree_le_von_mangoldt n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, log_deriv_archimedean_gamma hFE K hs, log_deriv_gamma_complex hs0, ← logDeriv_apply]
    unfold Core.weighted_series_term_1
    push_cast
    ring

theorem galois_valuation_of_column_minor (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K] :
    Core.l_series_condition (column_minor_polynomial hFE K) := by
  intro s
  rw [column_minor_polynomial_one_sub hFE K, column_minor_conj hFE K, Complex.norm_conj]

end DedekindSeries

end Deduction_1
