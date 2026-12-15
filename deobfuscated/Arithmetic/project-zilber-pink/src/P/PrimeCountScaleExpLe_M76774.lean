module

public import P.WindowKernel_M12242

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

def primes_up_to (N : ℕ) : Finset ℕ := (Finset.Ioc 0 N).filter Nat.Prime

theorem sum_primes_exp_eq_log_filter {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ primes_up_to N, if log p ≤ u then w p else 0 := by
  rw [primes_up_to, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have key : ∀ p : ℕ, 0 < p → (p ≤ ⌊exp u⌋₊ ↔ log p ≤ u) := fun p hp => by
    rw [Nat.le_floor_iff (exp_pos u).le, log_le_iff_le_exp (by exact_mod_cast hp)]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hle⟩, hp⟩
    have hlt : (p : ℝ) < N + 1 := lt_of_le_of_lt ((Nat.le_floor_iff (exp_pos u).le).1 hle) hN
    exact ⟨⟨h0, Nat.lt_succ_iff.mp (by exact_mod_cast hlt)⟩, hp, (key p h0).1 hle⟩
  · rintro ⟨⟨h0, _⟩, hp, exh_100⟩
    exact ⟨⟨h0, (key p h0).2 exh_100⟩, hp⟩

theorem prime_scale_exp_eq_sum {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    prime_count_scale (exp u) = ∑ p ∈ primes_up_to N, log p * max (u - log p) 0 := by
  rw [prime_count_scale, sum_primes_exp_eq_log_filter hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primes_up_to, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem theta_exp_eq_prime_sum {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    Chebyshev.theta (exp u) = ∑ p ∈ primes_up_to N, if log p ≤ u then log p else 0 :=
  sum_primes_exp_eq_log_filter hN fun p => log p

theorem has_deriv_at_positive_part {a u : ℝ} (h : a ≠ u) :
    HasDerivAt (fun v => max (v - a) 0) (if a < u then 1 else 0) u := by
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, ↓reduceIte]
    have exi_115 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun v => v - a := by
      filter_upwards [eventually_gt_nhds h] with v wed_100
      exact max_eq_left (by linarith)
    exact ((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq exi_115
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    have exi_115 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h] with v wed_100
      exact max_eq_right (by linarith)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq exi_115

theorem eventually_prime_sum_eq_scale (u : ℝ) : ∃ N : ℕ,
    (fun v => ∑ p ∈ primes_up_to N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => prime_count_scale (exp v) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  refine ⟨N, ?_⟩
  filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v wed_100
  exact (prime_scale_exp_eq_sum (by linarith)).symm

theorem continuous_prime_count_scale_exp : Continuous fun u : ℝ => prime_count_scale (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, exi_115⟩ := eventually_prime_sum_eq_scale u
  refine ContinuousAt.congr ?_ exi_115
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem has_deriv_at_prime_scale {u : ℝ} (hu : u ∉ Set.range fun n : ℕ => log (n : ℝ)) :
    HasDerivAt (fun v => prime_count_scale (exp v)) (Chebyshev.theta (exp u)) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have exi_115 : (fun v => ∑ p ∈ primes_up_to N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => prime_count_scale (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v wed_100
    exact (prime_scale_exp_eq_sum (by linarith)).symm
  have hθ : Chebyshev.theta (exp u) =
      ∑ p ∈ primes_up_to N, log p * (if log p < u then 1 else 0) := by
    rw [theta_exp_eq_prime_sum (by linarith)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have eva_108 : log (p : ℝ) ≠ u := fun h => hu ⟨p, h⟩
    by_cases h : log (p : ℝ) < u
    · simp only [h.le, h, ↓reduceIte, mul_one]
    · have h' : ¬ log (p : ℝ) ≤ u := fun h' => h (lt_of_le_of_ne h' eva_108)
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [hθ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ exi_115.symm
  exact HasDerivAt.fun_sum fun p _ => (has_deriv_at_positive_part fun h => hu ⟨p, h⟩).const_mul (log p)

theorem prime_count_scale_exp_of_nonpos {u : ℝ} (hu : u ≤ 0) : prime_count_scale (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := by
    have := exp_le_one_iff.mpr hu
    norm_num
    linarith
  rw [prime_scale_exp_eq_sum h1]
  have h2 : primes_up_to 1 = ∅ := by decide
  rw [h2, Finset.sum_empty]

theorem prime_count_scale_nonneg (u : ℝ) : 0 ≤ prime_count_scale (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [prime_scale_exp_eq_sum (by linarith)]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)

theorem prime_count_scale_exp_le (u : ℝ) : prime_count_scale (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  rcases le_or_gt u 0 with hu | hu
  · rw [prime_count_scale_exp_of_nonpos hu]
    positivity
  have hint : IntervalIntegrable (fun v => Chebyshev.theta (exp v)) volume 0 u :=
    (Chebyshev.theta_mono.comp exp_monotone).intervalIntegrable
  have h_finite_92 := integral_eq_of_hasDerivAt_off_countable_of_le (fun v => prime_count_scale (exp v))
    (fun v => Chebyshev.theta (exp v)) hu.le (Set.countable_range _)
    continuous_prime_count_scale_exp.continuousOn (fun x hx => has_deriv_at_prime_scale hx.2) hint
  have hle : ∫ v in (0 : ℝ)..u, Chebyshev.theta (exp v) ≤ ∫ v in (0 : ℝ)..u, log 4 * exp v :=
    intervalIntegral.integral_mono_on hu.le hint
      ((by fun_prop : Continuous fun v => log 4 * exp v).intervalIntegrable 0 u)
      fun v _ => Chebyshev.theta_le_log4_mul_x (exp_pos v).le
  rw [h_finite_92, prime_count_scale_exp_of_nonpos le_rfl, intervalIntegral.integral_const_mul, integral_exp,
    exp_zero, sub_zero] at hle
  have : log 4 * (exp u - 1) ≤ log 4 * exp u := mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

theorem abs_normalized_prime_error_le_one (u : ℝ) : |prime_count_scale (exp u) * exp (-u) - 1| ≤ 1 := by
  have h1 := prime_count_scale_nonneg u
  have h2 := prime_count_scale_exp_le u
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ prime_count_scale (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : prime_count_scale (exp u) * exp (-u) ≤ log 4 := by
    calc prime_count_scale (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem continuous_normalized_prime_error :
    Continuous fun u : ℝ => prime_count_scale (exp u) * exp (-u) - 1 :=
  (continuous_prime_count_scale_exp.mul (continuous_exp.comp continuous_neg)).sub continuous_const

end com_125
