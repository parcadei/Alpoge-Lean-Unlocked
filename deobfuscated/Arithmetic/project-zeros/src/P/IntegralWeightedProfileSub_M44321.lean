module

public import P.LaplaceTruncatedWeightedSum_M95386

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

variable {a : ℕ → ℝ} {α : ℝ}

theorem integral_weighted_profile_sub (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (truncated_weighted_sum a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t)) - α / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t : ℝ, ((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      Complex.exp (-s * t) = (truncated_weighted_sum a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t) - α * Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (truncated_weighted_sum a (exp t) : ℂ) *
      Complex.exp (-(s + 1) * t)) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp
      (continuous_truncated_sum_exp a)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, norm_exp_neg_mul, Complex.norm_real,
      Real.norm_of_nonneg (truncated_weighted_sum_nonneg ha t)]
    have twisted_real_part_cosine_bound : (s + 1).re = s.re + 1 := by simp
    rw [twisted_real_part_cosine_bound]
    calc truncated_weighted_sum a (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right ((truncated_weighted_sum_le_prime_scale ha' t).trans
            (prime_count_scale_exp_le t)) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [integral_sub hP (hE.const_mul _), integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

theorem integrable_weighted_profile (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (weighted_sequence_sum a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (weighted_sequence_sum a α t : ℂ))
      (((truncated_weighted_sum a (exp x) * exp (-x) - α : ℝ) : ℂ)) x :=
    fun x _ => (has_deriv_at_weighted_sequence_sum a α x).ofReal_comp
  have wed_100 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have hco_100 : Continuous fun t : ℝ => (weighted_sequence_sum a α t : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_weighted_sequence_sum a α)
  have hlo_107 : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (weighted_sequence_sum a α t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrable_mul_exp_neg hs).const_mul (2 + |α|))
      (hco_100.mul hlo_107).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, norm_exp_neg_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_weighted_sequence_sum_le ha ha' α t
    rw [abs_of_pos ht'] at h1
    calc |weighted_sequence_sum a α t| * rexp (-(s.re * t)) ≤ (2 + |α|) * t * rexp (-(s.re * t)) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = (2 + |α|) * (t * rexp (-(s.re * t))) := by ring
  have hu'v : IntegrableOn ((fun t : ℝ => ((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) :
      ℂ)) * fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (2 + |α|) * (rexp (-(s.re * t)) / ‖s‖)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖).const_mul (2 + |α|))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp (continuous_normalized_truncated_sum a α)).mul
        (hlo_107.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_normalized_truncation_sub_le ha ha' α t)
      (div_nonneg (exp_pos _).le hsn.le)
  have h0 : Tendsto ((fun t : ℝ => (weighted_sequence_sum a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (weighted_sequence_sum a α t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := hco_100.mul (hlo_107.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, weighted_sequence_sum, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (weighted_sequence_sum a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖).const_mul (2 + |α|)
    rw [zero_div, mul_zero] at ha0
    refine squeeze_zero_norm' ?_ ha0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_exp_neg_mul, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := abs_weighted_sequence_sum_le ha ha' α t
    rw [abs_of_nonneg ht] at h1
    calc |weighted_sequence_sum a α t| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ (2 + |α|) * t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = (2 + |α|) * (t * rexp (-(s.re * t)) / ‖s‖) := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu wed_100 huv hu'v h0 hinf
  rw [h]
  have h_loc_24305 : ∀ t : ℝ, ((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((truncated_weighted_sum a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [h_loc_24305]
  rw [integral_const_mul]
  ring

end com_125
