module

public import P.IntegrableOnWeightMul_M04353

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem prime_weight_integral_identity {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, continuous_weight T v * (v + window_kernel v) =
      prime_weight_function T + 4 * T + ∫ u in Ioi (0 : ℝ), continuous_weight 0 u * u := by
  have adj_101 : 0 ≤ T := ht.trans hT
  have hD := continuous_window_kernel
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v wed_100 => by simp [continuous_weight_eq_zero_of_le (not_lt.1 wed_100.2)])]
  have hs := integral_ioi_translate
    (fun u => continuous_weight T (u + T) * ((u + T) + window_kernel (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ Ioi (0 : ℝ), continuous_weight T (u + T) * ((u + T) + window_kernel (u + T)) =
      continuous_weight 0 u * window_kernel (T + u) + T * continuous_weight 0 u +
        continuous_weight 0 u * u := by
    intro u _
    rw [continuous_weight_add_shift, add_comm u T]
    ring
  have h_loc_20842 : ∀ u, 0 ≤ u → |window_kernel (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := abs_window_kernel_le (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have ist_101 : IntegrableOn (fun u => continuous_weight 0 u * window_kernel (T + u)) (Ioi 0) :=
    integrable_on_weight_mul 0 le_rfl (by fun_prop) h_loc_20842
  have ite_101 : IntegrableOn (fun u => continuous_weight 0 u * 1) (Ioi 0) :=
    integrable_on_weight_mul 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have ite_102 : IntegrableOn (fun u => continuous_weight 0 u * u) (Ioi 0) :=
    integrable_on_weight_mul 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have h_integrable_82 : IntegrableOn (fun u => T * continuous_weight 0 u) (Ioi 0) := by
    have h := ite_101.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi exists_ad_nilpotent_eigenvector_of_row_pairings, integral_add
    (f := fun u => continuous_weight 0 u * window_kernel (T + u) + T * continuous_weight 0 u)
    (ist_101.add h_integrable_82) ite_102,
    integral_add ist_101 h_integrable_82, integral_const_mul, integral_continuous_weight_eq_four]
  have hS : ∫ u in Ioi (0 : ℝ), continuous_weight 0 u * window_kernel (T + u) =
      prime_weight_function T := by
    unfold prime_weight_function translated_weight_sum
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [continuous_weight_eq_exp_sum (le_of_lt hu)]
  rw [hS]
  ring

theorem kernel_integral_eq_weight_diff {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * prime_count_scale (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (prime_weight_function (Real.log x') - prime_weight_function (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have exc_101 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_loc_16547 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := continuous_window_kernel
  have hP := continuous_prime_count_scale_exp
  have c1 := continuous_cutoff_continuous (Real.log x)
  have c2 := continuous_cutoff_continuous (Real.log x')
  have hwt := integrable_kernel_diff_mul hx hxx hP prime_count_scale_nonneg
    prime_count_scale_exp_le
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (continuous_cutoff t v - continuous_cutoff t' v) *
      (1 + (prime_count_scale (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [real_measure_kernel]
    ring
  have hb : ∀ v, 0 ≤ v → |v + window_kernel v| ≤ 0 + 2 * v :=
    fun v wed_100 => abs_add_window_kernel_le wed_100
  have h1 := integrable_on_weight_mul t exc_101 (f := fun v => v + window_kernel v)
    (by fun_prop) hb
  have h2 := integrable_on_weight_mul t' exc_101 (f := fun v => v + window_kernel v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (continuous_weight t v - continuous_weight t' v) *
      (v + window_kernel v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (continuous_cutoff t v - continuous_cutoff t' v) * (v + window_kernel v) := by
    fun_prop
  have house_zero_2 : Tendsto (fun v => (continuous_cutoff t v - continuous_cutoff t' v) * (v + window_kernel v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [cutoff_eq_zero_of_le le_rfl, cutoff_eq_zero_of_le h_loc_16547] using h
  have hinf : Tendsto (fun v => (continuous_cutoff t v - continuous_cutoff t' v) * (v + window_kernel v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v wed_100
    obtain ⟨n0, n1⟩ := cutoff_difference_le_exp h_loc_16547 v
    have hbv := abs_add_window_kernel_le wed_100
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (continuous_cutoff t v - continuous_cutoff t' v) * |v + window_kernel v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have h_loc_9527 := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => continuous_cutoff t v - continuous_cutoff t' v)
    (u' := fun v => continuous_weight t v - continuous_weight t' v)
    (v := fun v => v + window_kernel v)
    (v' := fun v => 1 + (prime_count_scale (rexp v) * rexp (-v) - 1))
    (fun v _ => (has_deriv_at_cutoff t v).sub (has_deriv_at_cutoff t' v))
    (fun v _ => (hasDerivAt_id' v).add (has_deriv_at_window_kernel v))
    huv hu'v house_zero_2 hinf
  beta_reduce at h_loc_9527
  have hlhs : ∫ v in Ioi t, (real_measure_kernel t v - real_measure_kernel t' v) * prime_count_scale (rexp v) =
      ∫ v in Ioi t, (continuous_cutoff t v - continuous_cutoff t' v) *
        (1 + (prime_count_scale (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [real_measure_kernel]
    ring
  have hsplit : ∫ v in Ioi t, (continuous_weight t v - continuous_weight t' v) *
      (v + window_kernel v) =
      (∫ v in Ioi t, continuous_weight t v * (v + window_kernel v)) -
        ∫ v in Ioi t, continuous_weight t' v * (v + window_kernel v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, h_loc_9527, hsplit, prime_weight_integral_identity exc_101 le_rfl,
    prime_weight_integral_identity exc_101 h_loc_16547]
  ring

end com_125
