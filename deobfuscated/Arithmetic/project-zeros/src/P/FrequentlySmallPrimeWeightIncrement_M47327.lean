module

public import P.PrimeWeightIntegralIdentity_M77103

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem kernel_integral_le_prime_sum {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * prime_count_scale (rexp v) ≤
      ∑ p ∈ primes_up_to N, Real.log p *
          (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ primes_up_to N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := continuous_prime_count_scale_exp
  have hQ := continuous_finite_log_sum (primes_up_to N)
  have h_mem_608 : ∀ v, finite_set_weight_1 (primes_up_to N) v ≤ Real.log 4 * rexp v := fun v =>
    (finite_prime_sum_le_count_scale hprime v).trans (prime_count_scale_exp_le v)
  have ist_101 := integrable_kernel_diff_mul hx hxx hQ (finite_prime_sum_nonneg _) h_mem_608
  have hg0 : ∀ v, 0 ≤ prime_count_scale (rexp v) - finite_set_weight_1 (primes_up_to N) v := fun v =>
    sub_nonneg.2 (finite_prime_sum_le_count_scale hprime v)
  have h_le_472 : ∀ v, prime_count_scale (rexp v) - finite_set_weight_1 (primes_up_to N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [prime_count_scale_exp_le v, finite_prime_sum_nonneg (primes_up_to N) v]
  have ite_101 := integrable_kernel_diff_mul hx hxx
    (g := fun v => prime_count_scale (rexp v) - finite_set_weight_1 (primes_up_to N) v) (hP.sub hQ) hg0 h_le_472
  have h_lt_599 : ∀ v, v ≤ Real.log N → prime_count_scale (rexp v) - finite_set_weight_1 (primes_up_to N) v = 0 := by
    intro v wed_100
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN
    have exi_115 : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 wed_100).trans_eq (Real.exp_log lie_103)
      linarith
    rw [prime_scale_exp_eq_sum exi_115, finite_set_weight_1, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * prime_count_scale (rexp v) =
      (∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) *
        finite_set_weight_1 (primes_up_to N) v) +
      ∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) *
        (prime_count_scale (rexp v) - finite_set_weight_1 (primes_up_to N) v) := by
    rw [← integral_add ist_101 ite_101]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, prime_scale_diff_eq_integral (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := integral_log_tail hx hxx (by exact_mod_cast hN) hg0 h_le_472 h_lt_599
  linarith

theorem measure_condition_of_prime_bound {δ : ℝ} (hδ : δ ≤ 1) (h : prime_measure_tolerance δ) : eventual_prime_scale_difference_bound δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, int_109, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have h_le_2045 : 0 < x' := by linarith
  have map_zeta_ratio : 1 ≤ Z := by nlinarith
  have h_diff : 0 < Z := by linarith
  have h_le_4077 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (prime_scale_ratio_sub_nonneg hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, h_loc_22801⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h_loc_22801, hS p hpS⟩
  have h_mem_894 : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [prime_scale_diff_eq_integral (fun p hp => (h_mem_894 p hp).pos) hx1 hxx]
    refine integral_log_tail hx1 hxx map_zeta_ratio (finite_prime_sum_nonneg _)
      (fun v => (finite_prime_sum_le_count_scale h_mem_894 v).trans (prime_count_scale_exp_le v)) (fun v wed_100 => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have h_loc_22801 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have exh_100 : Real.log Z < Real.log p := Real.log_lt_log h_diff h_loc_22801
    rw [max_eq_right (by linarith), mul_zero]
  have integral_finset : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ h_diff (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem frequently_small_prime_weight_increment {δ : ℝ} (h_arg_12566 : δ ≤ 1) (h : eventual_prime_scale_difference_bound δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      prime_weight_function t' - prime_weight_function t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht exc_101
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp exc_101
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have h_le_2045 : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have local_valuation_transfer_of_variable_family := kernel_integral_eq_weight_diff hx1 hxx
    rw [Real.log_exp] at local_valuation_transfer_of_variable_family
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (prime_weight_function (Real.log x') - prime_weight_function t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := kernel_integral_le_prime_sum hx1 hxx hN
      rw [Real.log_exp, local_valuation_transfer_of_variable_family] at h1
      have h2 := hS (primes_up_to N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have h_le_6383 : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div h_le_2045.ne' hx0.ne', Real.log_exp]
    have ten_101 : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [h_le_6383, ten_101] at hle
    linarith

end com_125
