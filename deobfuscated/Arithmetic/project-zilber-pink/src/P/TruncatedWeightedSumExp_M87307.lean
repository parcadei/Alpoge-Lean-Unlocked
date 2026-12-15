module

public import P.GaloisPrimeWeight_M29208
public import P.PrimeCountScaleExpLe_M76774
public import P.AbsWindowKernelLe_M83020

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

theorem truncated_weighted_sum_exp (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    truncated_weighted_sum a (exp u) = ∑ p ∈ primes_up_to N, a p * log p * max (u - log p) 0 := by
  rw [truncated_weighted_sum, sum_primes_exp_eq_log_filter hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primes_up_to, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem continuous_truncated_sum_exp (a : ℕ → ℝ) :
    Continuous fun u : ℝ => truncated_weighted_sum a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have exi_115 : (fun v => ∑ p ∈ primes_up_to N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => truncated_weighted_sum a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v wed_100
    exact (truncated_weighted_sum_exp a (by linarith)).symm
  refine ContinuousAt.congr ?_ exi_115
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem truncated_weighted_sum_nonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ truncated_weighted_sum a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [truncated_weighted_sum_exp a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem truncated_weighted_sum_le_prime_scale {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    truncated_weighted_sum a (exp u) ≤ prime_count_scale (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [truncated_weighted_sum_exp a (by linarith), prime_scale_exp_eq_sum (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem abs_normalized_truncated_sum_sub_le {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |truncated_weighted_sum a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := truncated_weighted_sum_nonneg ha u
  have h2 := (truncated_weighted_sum_le_prime_scale ha' u).trans (prime_count_scale_exp_le u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ truncated_weighted_sum a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : truncated_weighted_sum a (exp u) * exp (-u) ≤ log 4 := by
    calc truncated_weighted_sum a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem abs_normalized_truncation_sub_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |truncated_weighted_sum a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := abs_normalized_truncated_sum_sub_le ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |truncated_weighted_sum a (exp u) * exp (-u) - α|
      ≤ |truncated_weighted_sum a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem continuous_normalized_truncated_sum (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => truncated_weighted_sum a (exp u) * exp (-u) - α :=
  ((continuous_truncated_sum_exp a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem has_deriv_at_weighted_sequence_sum (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (weighted_sequence_sum a α)
      (truncated_weighted_sum a (exp t) * exp (-t) - α) t :=
  ((continuous_normalized_truncated_sum a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_weighted_sequence_sum (a : ℕ → ℝ) (α : ℝ) :
    Continuous (weighted_sequence_sum a α) :=
  continuous_iff_continuousAt.2 fun t => (has_deriv_at_weighted_sequence_sum a α t).continuousAt

theorem abs_weighted_sequence_sum_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |weighted_sequence_sum a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => truncated_weighted_sum a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_normalized_truncation_sub_le ha ha' α u
  simpa [weighted_sequence_sum, Real.norm_eq_abs] using h

theorem lipschitz_weighted_sequence_sum {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (weighted_sequence_sum a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := continuous_normalized_truncated_sum a α
  rw [Real.dist_eq, Real.dist_eq, weighted_sequence_sum, weighted_sequence_sum,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => truncated_weighted_sum a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_normalized_truncated_sum_sub_le ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end com_125
