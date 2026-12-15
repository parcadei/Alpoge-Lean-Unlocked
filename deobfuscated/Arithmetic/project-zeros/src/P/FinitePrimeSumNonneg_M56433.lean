module

public import P.IntegrablePositivePartMulKernel_M16688

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem finite_prime_sum_nonneg (S : Finset ℕ) (v : ℝ) : 0 ≤ finite_set_weight_1 S v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _)

theorem continuous_finite_log_sum (S : Finset ℕ) : Continuous (finite_set_weight_1 S) := by
  unfold finite_set_weight_1
  exact continuous_finsetSum _ fun p _ => by fun_prop

theorem finite_prime_sum_le_count_scale {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    finite_set_weight_1 S v ≤ prime_count_scale (rexp v) := by
  have hN : rexp v < (max (S.sup id) ⌈rexp v⌉₊ : ℕ) + 1 := by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith
  rw [prime_scale_exp_eq_sum hN]
  unfold finite_set_weight_1
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _))
  simp only [primes_up_to, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem kernel_difference_mul_le {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ Real.log 4 * rexp v) :
    (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' * rexp (-v) := by
  have hx0 : 0 < x := by linarith
  have h_le_2045 : 0 < x' := by linarith
  have h_le_2234 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  obtain ⟨_, shifted_commutator_sandwich_eq_zero⟩ := kernel_difference_bound h_le_2234 v
  have exi_115 : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
  calc (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v
      ≤ (12 * rexp (Real.log x' - v) * rexp (-v)) * (Real.log 4 * rexp v) :=
        mul_le_mul shifted_commutator_sandwich_eq_zero hg hg0 (by positivity)
    _ = 12 * Real.log 4 * x' * rexp (-v) := by
      rw [Real.exp_sub, Real.exp_log h_le_2045, div_eq_mul_inv, ← Real.exp_neg]
      linear_combination (12 * Real.log 4 * x' * rexp (-v)) * exi_115

theorem integrable_kernel_diff_mul {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (mem_bot_of_is_algebraic : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    IntegrableOn (fun v => (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v)
      (Ioi (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have h_le_2234 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h1 := continuous_cutoff_continuous (Real.log x)
  have h2 := continuous_cutoff_continuous (Real.log x')
  have hcont : Continuous fun v =>
      (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v := by
    unfold real_measure_kernel
    fun_prop
  have hE : IntegrableOn (fun v => 12 * Real.log 4 * x' * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  obtain ⟨com_109, _⟩ := kernel_difference_bound h_le_2234 v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg com_109 (hg0 v))]
  exact kernel_difference_mul_le hx hxx (hg0 v) (hg v)

theorem integral_log_tail {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (int_109 : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v)
    (h_lt_599 : ∀ v, v ≤ Real.log Z → g v = 0) :
    ∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' / Z := by
  have hx0 : 0 < x := by linarith
  have h_le_2234 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hc : 0 ≤ 12 * Real.log 4 * x' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have : 0 < x' := by linarith
    positivity
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ → ℝ,
      B = Set.indicator (Ioi (Real.log Z)) fun v => 12 * Real.log 4 * x' * rexp (-v) := ⟨_, rfl⟩
  have hBi : Integrable B := by
    rw [h_arg_4920]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (Real.log Z) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  have hB : ∫ v, B v = 12 * Real.log 4 * x' / Z := by
    rw [h_arg_4920, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v ≤ B v := by
    intro v
    by_cases wed_100 : Real.log Z < v
    · rw [h_arg_4920, Set.indicator_of_mem (Set.mem_Ioi.2 wed_100)]
      exact kernel_difference_mul_le hx hxx (hg0 v) (hg v)
    · rw [h_lt_599 v (not_lt.1 wed_100), mul_zero, h_arg_4920, Set.indicator_of_notMem (fun h => wed_100 (Set.mem_Ioi.1 h))]
  have hB0 : ∀ v, 0 ≤ B v := fun v => by
    rw [h_arg_4920]
    exact Set.indicator_nonneg (fun v _ => mul_nonneg hc (Real.exp_pos _).le) v
  calc ∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (kernel_difference_bound h_le_2234 v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * Real.log 4 * x' / Z := hB

end com_125
