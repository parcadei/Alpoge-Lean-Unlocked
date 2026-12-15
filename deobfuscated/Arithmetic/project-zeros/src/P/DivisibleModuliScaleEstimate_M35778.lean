module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.InvariantPairMidpoint_M57808
public import P.SevenLeScale_M02033
public import P.ExcessProfileSelfComparison_M65972
public import P.IntegrableOnDivOfSupport_M55053
public import P.NegativePowerErrorBound_M60579

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem scale_gap_error_estimate {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (height_cons_one_le_sum : 0 ≤ v)
    (wed_100 : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have h_loc_16341 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_4145 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_loc_16341 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_loc_16341
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have exc_101 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow pol_110 (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_16547 : t ^ 2 ≤ t := by nlinarith
  have scaled_root_bound : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have intertwine_transformed_operator : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
    norm_num
  have habs := abs_le.mp hs
  have h_loc_21124 : 0 < 1 / T := one_div_pos.mpr adj_101
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases symmetric_shear_conjugation : 0 ≤ g
    · rw [Real.sq_sqrt symmetric_shear_conjugation]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ height_cons_one_le_sum hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg exc_101
  have h3 : t ≤ P * t := le_mul_of_one_le_left exc_101 hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have h_loc_11712 : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add adj_101, ← Real.rpow_add adj_101, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  nlinarith

theorem divisible_moduli_scale_estimate : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, modular_divisibility_data_condition_1 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.InvariantPairApproximation sc Q a) → Nonempty (w.InvariantPairApproximation sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.InvariantPairApproximation sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ResidueCellEstimate w sc q' (fun m μ => min (a m μ) θ), ResidueMomentBounds ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.InvariantPairApproximation sc Q₂ a) → Nonempty (w.InvariantPairApproximation sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_loc_1150 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), ResidueMomentBounds h_loc_1150) →
    ∀ {ζ : ResidueCellEstimate w sc q a} {h_loc_3898 : ResidueCellEstimate w sc q fun m μ => min (a m μ) θ}
      {h_arg_11793 : ResidueCellEstimate w sc q fun m μ => a m μ - θ}, ResidueMomentBounds ζ → ResidueMomentBounds h_loc_3898 → ResidueMomentBounds h_arg_11793 →
    SquareCornerBounds (global_bound_of_projective_image θ ζ.toInv_100) h_arg_11793.toInv_100 (neg_mul_error_bound sc 4) := by
  obtain ⟨c, hc⟩ := ResidueIntegration.modulus_divisor_weight_estimate
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ h_loc_21966 ⟨MatrixParameterBounds⟩ ⟨SiegelAnalyticHypotheses⟩ ⟨h_loc_6438⟩ hζ' Q₂ _ hQ₂ h_le_3885 ⟨h_arg_8877⟩ ⟨h_loc_24438⟩ ⟨CommutingMultiplicative⟩
    ⟨h_loc_1150, h_arg_6199⟩ ζ h_loc_3898 h_arg_11793 hζ h_mem_1387 h_loc_11328
  intro X hX
  have h_loc_18716 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ h_loc_21966 hQ₂
    h_le_3885 ⟨SiegelAnalyticHypotheses⟩ ⟨h_loc_24438⟩ hζ' h_mem_1387 X hX
  have hei_109 := ResidueIntegration.log_modulus_integral_bound hT hθ hQ h_loc_21966 hQ₂ h_le_3885 MatrixParameterBounds h_loc_6438 h_arg_8877 hζ h_loc_11328 hX
  have h_loc_19040 : SquareCornerBounds ζ.toInv_100 h_loc_3898.toInv_100
      (√(weight_pair_discrepancy sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + neg_mul_error_bound sc 2 ^ 2 / 50)) :=
    fun Y hY => invariant_pair_midpoint hQ h_loc_21966 hT MatrixParameterBounds SiegelAnalyticHypotheses CommutingMultiplicative h_arg_6199 hζ h_mem_1387 hY
  rw [ResidueIntegration.excess_profile_self_comparison MatrixParameterBounds θ] at h_loc_19040
  have h_loc_11894 := SquareCornerBounds.global_bound_of_projective_image θ h_loc_19040 X hX
  have wed_100 : isi_100 ((global_bound_of_projective_image θ ζ.toInv_100).Y X) ≤ √(profile_comparison sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + neg_mul_error_bound sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have h_loc_16003 : isi_100 ((global_bound_of_projective_image θ ζ.toInv_100).Y X) ≤ dist ((global_bound_of_projective_image θ ζ.toInv_100).Y X) ((global_bound_of_projective_image θ h_loc_3898.toInv_100).Y X) +
        isi_100 ((global_bound_of_projective_image θ h_loc_3898.toInv_100).Y X) := dist_triangle _ _ _
    linarith
  have hg : profile_comparison sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(h_loc_6438.supp m μ h).1, lt_of_lt_of_le (h_loc_6438.supp m μ h).2 sc.lower_scale_le_height⟩
    exact (profile_comparison_self_le_log h_loc_6438.concatenate_intervals.1 h_loc_6438.le_one h_le_6454 hs).trans hT.2.1
  have hsq := scale_gap_error_estimate hT.1 hg (h_loc_11328.norm_sq_eq_step_sum X hX) (matrix_norm_nonneg _) wed_100 hei_109
  have hd : dist ((global_bound_of_projective_image θ ζ.toInv_100).Y X) (h_arg_11793.Y X) ^ 2 ≤ neg_mul_error_bound sc 4 ^ 2 := by
    rw [dist_sq_eq_symm_integral]
    exact hsq
  have has_matrix_derivative_at_ratio := dist_nonneg (x := (global_bound_of_projective_image θ ζ.toInv_100).Y X) (y := h_arg_11793.Y X)
  have he0 : 0 ≤ neg_mul_error_bound sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
