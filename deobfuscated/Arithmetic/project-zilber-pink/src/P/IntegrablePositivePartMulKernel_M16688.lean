module

public import P.IntegralExpNegMulIoi_M09912
public import P.PrimeCountScaleExpLe_M76774

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

noncomputable def real_measure_kernel (T v : ℝ) : ℝ :=
  continuous_cutoff T v * rexp (-v)

noncomputable def finite_set_weight_1 (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * max (v - Real.log p) 0

theorem integral_ioi_translate (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x => x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    ext x
    simp [← sub_eq_add_neg]
  rw [hs] at h
  rw [← h]
  simp [sub_eq_add_neg]

theorem prime_scale_div_eq_integral {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ Real.log x) :
    prime_scale_1 (x / p) / x =
      ∫ v in Ioi L, max (v - Real.log p) 0 * real_measure_kernel (Real.log x) v := by
  have hxp : x / p = rexp (-(Real.log p - Real.log x)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hp]
  rw [hxp, prime_scale_eq_integral,
    integral_ioi_translate _ (Real.log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi hL) (fun v wed_100 => by
      have hv' : v ≤ Real.log x := not_lt.1 wed_100.2
      simp [real_measure_kernel, cutoff_eq_zero_of_le hv'])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h1 : continuous_cutoff 0 (v - Real.log x) = continuous_cutoff (Real.log x) v := by
    simp only [continuous_cutoff]
    ring_nf
  have h2 : rexp (-(v - Real.log x)) = rexp (-v) * x := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg]
    ring
  simp only [real_measure_kernel]
  rw [h1, h2]
  ring_nf

theorem measure_kernel_bounds (T v : ℝ) : 0 ≤ real_measure_kernel T v ∧ real_measure_kernel T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := continuous_cutoff_bounds T v
  have he := Real.exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem kernel_difference_bound {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ real_measure_kernel t v - real_measure_kernel t' v ∧
      real_measure_kernel t v - real_measure_kernel t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := cutoff_difference_le_exp h v
  have he := Real.exp_pos (-v)
  simp only [real_measure_kernel, ← sub_mul]
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h1 he.le⟩

theorem integrable_positive_part_mul_kernel (a T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => max (v - a) 0 * real_measure_kernel T v) (Ioi L) := by
  have hc := continuous_cutoff_continuous T
  have hcont : Continuous fun v => max (v - a) 0 * real_measure_kernel T v := by
    unfold real_measure_kernel
    fun_prop
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hL)
  refine (((integrable_mul_exp_neg one_pos).const_mul 4).add
    ((integrable_on_exp_neg_mul one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := measure_kernel_bounds T u
  have hu' : (0 : ℝ) < u := hu
  have hm : max (u - a) 0 ≤ u + |a| := max_le (by linarith [neg_abs_le a])
    (by linarith [abs_nonneg a])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp only [Pi.add_apply, one_mul]
  calc max (u - a) 0 * real_measure_kernel T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul hm h4 h0 (by linarith [abs_nonneg a])
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem prime_scale_diff_eq_integral {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') =
      ∫ v in Ioi (Real.log x),
        (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * finite_set_weight_1 S v := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_le_2234 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h_loc_5629 : ∀ p ∈ S, Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') =
      ∫ v in Ioi (Real.log x), Real.log p * (max (v - Real.log p) 0 * real_measure_kernel (Real.log x) v -
        max (v - Real.log p) 0 * real_measure_kernel (Real.log x') v) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [prime_scale_div_eq_integral hx0 hp0 le_rfl,
      prime_scale_div_eq_integral (hx0.trans_le hxx) hp0 h_le_2234, ← integral_sub
        (integrable_positive_part_mul_kernel _ _ hL) (integrable_positive_part_mul_kernel _ _ hL),
      ← integral_const_mul]
  rw [Finset.sum_congr rfl h_loc_5629, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [finite_set_weight_1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro p _
    exact ((integrable_positive_part_mul_kernel _ _ hL).sub
      (integrable_positive_part_mul_kernel _ _ hL)).const_mul _

theorem prime_scale_ratio_sub_nonneg {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_le_2234 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  rw [prime_scale_div_eq_integral hx0 hp le_rfl,
    prime_scale_div_eq_integral (hx0.trans_le hxx) hp h_le_2234, ← integral_sub
      (integrable_positive_part_mul_kernel _ _ hL) (integrable_positive_part_mul_kernel _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (kernel_difference_bound h_le_2234 v).1

end com_125
