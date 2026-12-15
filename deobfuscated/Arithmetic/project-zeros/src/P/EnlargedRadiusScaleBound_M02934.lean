module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2

theorem enlarged_radius_scale_bound {T extension_set_of_finset R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (h_le_1812 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (extension_set_of_finset * R + 2 * δ)) :
    nb * (extension_set_of_finset * R * Real.log (2 * R / δ)) + nb * (extension_set_of_finset * S * Real.log (2 * S / δ)) ≤ extension_set_of_finset * T ^ 3 := by
  have adj_101 : 0 < T := by linarith
  have prime_bound_le : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ extension_set_of_finset := by linarith
  have h_ne_zero_1225 : 0 ≤ nb := by linarith
  have h_le_3066 : nb ≤ T := by nlinarith
  have h_le_7751 : extension_set_of_finset ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_loc_6340
  have h_mem_2306 : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have h_le_2812 : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right h_le_3066 prime_bound_le.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ extension_set_of_finset * R := by nlinarith
    have h2 : extension_set_of_finset * R ≤ nb * (extension_set_of_finset * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * extension_set_of_finset * T := by
    rw [hS]
    have h1 : nb * (extension_set_of_finset * R) ≤ extension_set_of_finset * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have h_loc_3341 : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ prime_bound_le]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have h_loc_15062 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) prime_bound_le.le)
  have h_le_1007 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg h_loc_3341
  have h_lt_325 : 0 ≤ Real.log (2 * S / δ) := le_trans h_le_1007 h_loc_15062
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ prime_bound_le]
    have h4 : 4 * extension_set_of_finset ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, h_mem_2306, mul_one]
    rw [e]
    nlinarith
  have h_le_4605 : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have h_le_4414 : 0 < √T := Real.sqrt_pos.mpr adj_101
  have h_loc_3903 : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt adj_101.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos h_le_4414
    linarith
  have hlo_139 : 40 * extension_set_of_finset ≤ √T := by
    rw [Real.le_sqrt (by positivity) adj_101.le]
    have h_loc_9582 : (1600 : ℝ) ≤ extension_set_of_finset ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ extension_set_of_finset ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : extension_set_of_finset ^ 10 = extension_set_of_finset ^ 2 * extension_set_of_finset ^ 8 := by ring
    nlinarith [sq_nonneg extension_set_of_finset]
  have normalizer_reduction_1 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (extension_set_of_finset * R * Real.log (2 * R / δ)) ≤ nb * (extension_set_of_finset * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) h_loc_15062 h_le_1007
      (by positivity)) h_ne_zero_1225
  have hB : nb * (extension_set_of_finset * S * Real.log (2 * S / δ)) ≤ T * (extension_set_of_finset * (2 * extension_set_of_finset * T) * (10 * √T)) :=
    mul_le_mul h_le_3066 (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) normalizer_reduction_1 h_lt_325 (by positivity))
      (by positivity) adj_101.le
  have h_loc_1248 : √T * √T = T := Real.mul_self_sqrt adj_101.le
  have hC : 2 * (T * (extension_set_of_finset * (2 * extension_set_of_finset * T) * (10 * √T))) ≤ extension_set_of_finset * T ^ 3 := by
    have e : 2 * (T * (extension_set_of_finset * (2 * extension_set_of_finset * T) * (10 * √T))) = extension_set_of_finset * T ^ 2 * ((40 * extension_set_of_finset) * √T) := by ring
    rw [e]
    have h1 : (40 * extension_set_of_finset) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right hlo_139 h_le_4414.le
    rw [h_loc_1248] at h1
    have : extension_set_of_finset * T ^ 2 * ((40 * extension_set_of_finset) * √T) ≤ extension_set_of_finset * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem paired_coordinate_error_bound {T extension_set_of_finset ε K nb δ paired_coordinate_locus_1 : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ extension_set_of_finset) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (h_ne_zero_1225 : 0 ≤ nb) (h_le_3066 : nb ≤ T) (hδ : δ = 1 / T ^ 2) (h_loc_6700 : 0 ≤ paired_coordinate_locus_1)
    (hS2 : paired_coordinate_locus_1 ≤ 2 * (extension_set_of_finset + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √paired_coordinate_locus_1 + nb * δ + 4 * nb * δ ≤ 4 * extension_set_of_finset * (ε + 1 / T) * √K := by
  have adj_101 : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have exc_101 : 0 < t := by positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have h_loc_13320 : δ = t ^ 2 := by rw [hδ, ht]; ring
  have h_le_3179 : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one adj_101]; exact h_le_3066
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have h_le_3304 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have h_le_2812 : nb * δ ≤ t := by
    rw [h_loc_13320]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have h_le_8589 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [h_loc_13320]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos exc_101 3]
  have hsq : √paired_coordinate_locus_1 ≤ 2 * extension_set_of_finset * ε * √K + 2 * t := by
    have h_cont_24 : paired_coordinate_locus_1 ≤ (2 * extension_set_of_finset * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * extension_set_of_finset * ε * √K + 2 * t) ^ 2 =
          4 * extension_set_of_finset ^ 2 * ε ^ 2 * √K ^ 2 + 8 * extension_set_of_finset * ε * √K * t + 4 * t ^ 2 := by ring
      rw [h_le_3304] at e
      rw [e]
      have h1 : 2 * (extension_set_of_finset + 1) ^ 2 * ε ^ 2 * K ≤ 4 * extension_set_of_finset ^ 2 * ε ^ 2 * K := by
        have : 2 * (extension_set_of_finset + 1) ^ 2 ≤ 4 * extension_set_of_finset ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * extension_set_of_finset * ε * √K * t := by positivity
      linarith
    calc √paired_coordinate_locus_1 ≤ √((2 * extension_set_of_finset * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt h_cont_24
      _ = 2 * extension_set_of_finset * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * extension_set_of_finset * ε * √K + 7 * t ≤ 4 * extension_set_of_finset * (ε + t) * √K := by
    have e : 4 * extension_set_of_finset * (ε + t) * √K = 4 * extension_set_of_finset * ε * √K + 4 * extension_set_of_finset * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * extension_set_of_finset * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * extension_set_of_finset * √K * t := by
      have : (7 : ℝ) ≤ 4 * extension_set_of_finset * √K := by nlinarith
      nlinarith
    linarith
  linarith

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2
