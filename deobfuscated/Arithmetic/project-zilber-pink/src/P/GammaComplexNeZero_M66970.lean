import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindSeries

variable (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K]

private lemma complex_abs_discr_ne_zero (K : Type) [Field K] [NumberField K] :
    (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma gamma_complex_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  intro h
  have h2 := ((cpow_eq_zero_iff _ _).mp h).1
  have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact this h2

private lemma differentiable_at_real_gamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by funext z; simp
  rwa [e] at h

private lemma differentiable_at_complex_gamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero (gamma_complex_ne_zero hs))
  have e : (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ := by funext z; simp
  rwa [e] at h

theorem column_minor_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : column_minor_polynomial hFE K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hA : (((|(discr K : ℝ)| : ℝ) : ℂ)) ^ (s / 2) ≠ 0 := fun h ↦
    complex_abs_discr_ne_zero K ((cpow_eq_zero_iff _ _).mp h).1
  rw [completed_zeta_formula hFE K hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hA)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0))) (pow_ne_zero _ (gamma_complex_ne_zero hs0)))
    (dedekind_zeta_ne_zero (K := K) hs)

theorem log_deriv_archimedean_gamma {s : ℂ} (hs : 1 < s.re) :
    deriv (column_minor_polynomial hFE K) s / column_minor_polynomial hFE K s = 1 / s + 1 / (s - 1) +
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) + nrRealPlaces K * (deriv Gammaℝ s / Gammaℝ s) +
      nrComplexPlaces K * (deriv Gammaℂ s / Gammaℂ s) -
      LSeries (fun n ↦ (number_field_von_mangoldt K n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  set a : ℂ := (((|(discr K : ℝ)| : ℝ) : ℂ)) with h_arg_1638
  have ha : a ≠ 0 := complex_abs_discr_ne_zero K
  have hA : a ^ (s / 2) ≠ 0 := fun h ↦ ha ((cpow_eq_zero_iff _ _).mp h).1
  have h_loc_24413 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have analytic_polynomial_condition_13 : Gammaℂ s ≠ 0 := gamma_complex_ne_zero hs0
  have hB : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ h_loc_24413
  have hC : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ analytic_polynomial_condition_13
  have int_109 : dedekindZeta K s ≠ 0 := dedekind_zeta_ne_zero (K := K) hs
  have d0 : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have dA : DifferentiableAt ℂ (fun z : ℂ ↦ a ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl ha)
  have h_loc_7641 := differentiable_at_real_gamma hs0
  have h_loc_11996 := differentiable_at_complex_gamma hs0
  have h_le_1636 : DifferentiableAt ℂ (fun z ↦ Gammaℝ z ^ nrRealPlaces K) s := h_loc_7641.pow _
  have bounded_relation_complexity_of_projection : DifferentiableAt ℂ (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s := h_loc_11996.pow _
  have hermitian_coordinate_derivation : DifferentiableAt ℂ (dedekindZeta K) s := differentiable_at_dedekind_zeta (K := K) hs
  have hopen : {z : ℂ | 1 < z.re} ∈ nhds s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hs
  have heq : column_minor_polynomial hFE K =ᶠ[nhds s] (fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) *
      (fun z : ℂ ↦ a ^ (z / 2)) * (fun z ↦ Gammaℝ z ^ nrRealPlaces K) *
      (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K := by
    filter_upwards [hopen] with z hz
    rw [completed_zeta_formula hFE K hz]
    rfl
  rw [← logDeriv_apply, (logDeriv_congr_nhds heq).eq_of_nhds]
  have power_growth_estimate_of_le_pow : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1)) s ≠ 0 := mul_ne_zero h0 h1
  have polynomial_bound_by_sixth_power : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2))) s ≠ 0 :=
    mul_ne_zero power_growth_estimate_of_le_pow hA
  have eight_mul_sq_le_add_three_cube : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K)) s ≠ 0 := mul_ne_zero polynomial_bound_by_sixth_power hB
  have mixed_sum_le_cube : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K) * (fun z ↦ Gammaℂ z ^ nrComplexPlaces K)) s ≠ 0 :=
    mul_ne_zero eight_mul_sq_le_add_three_cube hC
  have definable_formula_exists_arrays := d0.mul d1
  have eva_104 := definable_formula_exists_arrays.mul dA
  have definable_exists_finite_coefficient_data := eva_104.mul h_le_1636
  have normal_level_polynomial_bound := definable_exists_finite_coefficient_data.mul bounded_relation_complexity_of_projection
  rw [logDeriv_mul s mixed_sum_le_cube int_109 normal_level_polynomial_bound hermitian_coordinate_derivation, logDeriv_mul s eight_mul_sq_le_add_three_cube hC definable_exists_finite_coefficient_data bounded_relation_complexity_of_projection, logDeriv_mul s polynomial_bound_by_sixth_power hB eva_104 h_le_1636,
    logDeriv_mul s power_growth_estimate_of_le_pow hA definable_formula_exists_arrays dA]
  rw [logDeriv_mul s h0 h1 d0 d1]
  rw [logDeriv_fun_pow h_loc_7641, logDeriv_fun_pow h_loc_11996]
  have e0 : logDeriv (fun z : ℂ ↦ z) s = 1 / s := logDeriv_id' s
  have e1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have eA : logDeriv (fun z : ℂ ↦ a ^ (z / 2)) s =
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ (z / 2)) (a ^ (s / 2) * Complex.log a * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl ha)
    rw [logDeriv_apply, hd.deriv, ofReal_div, ofReal_log (abs_nonneg _), ← h_arg_1638]
    push_cast
    field_simp
  have eZ : logDeriv (dedekindZeta K) s = -LSeries (fun n ↦ (number_field_von_mangoldt K n : ℂ)) s := by
    rw [logDeriv_apply, ← neg_log_deriv_dedekind_zeta_eq_lseries (K := K) hs]
    ring
  rw [e0, e1, eA, eZ, logDeriv_apply, logDeriv_apply]
  ring

end DedekindSeries

end Deduction_1
