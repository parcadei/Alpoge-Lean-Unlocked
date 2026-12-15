module

public import P.NegMulErrorBound_M48366
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem profile_comparison_self_le_3 (hT : modular_divisibility_data_condition_1 sc) (J : w.InvariantPairApproximation sc Q a) :
    profile_comparison sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lower_scale_le_height⟩
  exact (profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs).trans hT.2.1

theorem one_le_small_power (hT : modular_divisibility_data_condition_1 sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)

theorem error_mul_scale_le_one (hT : modular_divisibility_data_condition_1 sc) : 100 * sc.e * sc.T ≤ 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg adj_101.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have h_loc_6344 : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he adj_101.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one adj_101]
    exact sc.hundred_le_thirtieth_power
  nlinarith [h_loc_6344, hinv]

theorem uniformized_norm_sq_le (hT : modular_divisibility_data_condition_1 sc) (J : w.InvariantPairApproximation sc Q a) {X : characteristic_locus → ZMod Q} (hX : siegel_uniformization_1 X) :
    isi_100 (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hX)).2
  have hg := profile_comparison_self_le_3 hT J
  have h1 := one_le_small_power hT
  have h_loc_18083 := error_mul_scale_le_one hT
  linarith

theorem siegel_coordinate_sq_le (hT : modular_divisibility_data_condition_1 sc) (J : w.InvariantPairApproximation sc Q a) {ζ : ResidueCellEstimate w sc q a} (hζ : ResidueMomentBounds ζ)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) : isi_100 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.norm_sq_eq_step_sum X hX)).2
  have hg := profile_comparison_self_le_3 hT J
  have h1 := one_le_small_power hT
  have pol_110 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]
    linarith [sc.hundred_le_thirtieth_power]
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2
