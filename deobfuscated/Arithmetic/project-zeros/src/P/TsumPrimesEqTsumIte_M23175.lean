module

public import P.KernelTransformEqCutoffIntegral_M89799
public import P.FinitePrimeSumNonneg_M56433

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem tsum_primes_eq_tsum_ite_1 (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem cutoff_mul_truncated_sum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) *
        truncated_weighted_sum a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_loc_16547 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with h_arg_6956
  set t' := Real.log x' with h_arg_13882
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * real_measure_kernel t v - max (v - Real.log n) 0 * real_measure_kernel t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((integrable_positive_part_mul_kernel _ t ht).sub
        (integrable_positive_part_mul_kernel _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have com_102 : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (prime_scale_1 (x / n) / x - prime_scale_1 (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (integrable_positive_part_mul_kernel _ t ht)
        (integrable_positive_part_mul_kernel _ t' ht), ← prime_scale_div_eq_integral hx0 form_nonneg_of_mem
        le_rfl, ← prime_scale_div_eq_integral (hx0.trans_le hxx) form_nonneg_of_mem h_loc_16547]
    · simp [hF, hn]
  have house_nonneg_1 : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (kernel_difference_bound h_loc_16547 v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (real_measure_kernel t v - real_measure_kernel t' v) *
      truncated_weighted_sum a (rexp v)) (Ioi t) :=
    integrable_kernel_diff_mul hx hxx (continuous_truncated_sum_exp a)
      (truncated_weighted_sum_nonneg ha)
      (fun v => (truncated_weighted_sum_le_prime_scale ha' v).trans (prime_count_scale_exp_le v))
  have shear_error_le_max : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (real_measure_kernel t v - real_measure_kernel t' v) * truncated_weighted_sum a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [truncated_weighted_sum_exp a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ primes_up_to (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primes_up_to, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (real_measure_kernel t v - real_measure_kernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primes_up_to (max K N), (real_measure_kernel t v - real_measure_kernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (kernel_difference_bound h_loc_16547 v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have h_loc_544 : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (real_measure_kernel t v - real_measure_kernel t' v) *
      truncated_weighted_sum a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => house_nonneg_1 n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => shear_error_le_max N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (house_nonneg_1 n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact h_loc_544
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, ∑' n, F n v =
      (real_measure_kernel t v - real_measure_kernel t' v) * truncated_weighted_sum a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, truncated_weighted_sum_exp a (N := N) (by linarith), Finset.mul_sum,
      primes_up_to, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (real_measure_kernel t v - real_measure_kernel t' v) * truncated_weighted_sum a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (prime_scale_1 (x / n) / x - prime_scale_1 (x' / n) / x') else 0 :=
        tsum_congr com_102
    _ = _ := (tsum_primes_eq_tsum_ite_1 fun n => a n * Real.log n *
          (prime_scale_1 (x / n) / x - prime_scale_1 (x' / n) / x')).symm

theorem profile_log_sub_eq_prime_sum {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    real_sequence_profile a α (Real.log x') - real_sequence_profile a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_loc_16547 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h_loc_6867 : Continuous fun v => truncated_weighted_sum a (rexp v) * rexp (-v) :=
    (continuous_truncated_sum_exp a).mul (continuous_exp.comp continuous_neg)
  have h_loc_13043 : ∀ v, |truncated_weighted_sum a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using abs_normalized_truncated_sum_sub_le ha ha' le_rfl zero_le_one v
  have sublattice_degree_inequalities : IntegrableOn (fun v => truncated_weighted_sum a (rexp v) * rexp (-v) *
      (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v)) (Ioi 0) :=
    ((integrable_on_cutoff_tail h_loc_6867 h_loc_13043 (Real.log x') 0).sub
      (integrable_on_cutoff_tail h_loc_6867 h_loc_13043 (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have two_mul_I_ne_zero : IntegrableOn (fun v => α * (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v))
      (Ioi 0) :=
    ((integrable_on_cutoff_tail (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (integrable_on_cutoff_tail
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have house_zero_2 : ∫ v in Ioi 0, truncated_weighted_sum a (rexp v) * rexp (-v) *
      (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (real_measure_kernel (Real.log x) v - real_measure_kernel (Real.log x') v) *
        truncated_weighted_sum a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (sublattice_degree_inequalities.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (sublattice_degree_inequalities.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), truncated_weighted_sum a (rexp v) * rexp (-v) *
        (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v wed_100 => by
        rw [cutoff_eq_zero_of_le wed_100.2, cutoff_eq_zero_of_le (wed_100.2.trans h_loc_16547), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [real_measure_kernel]
    ring
  unfold real_sequence_profile
  rw [cutoff_difference_polynomial_identity (lipschitz_weighted_sequence_sum ha ha' hα hα')
    (has_deriv_at_weighted_sequence_sum a α) (continuous_normalized_truncated_sum a α)
    (abs_normalized_truncated_sum_sub_le ha ha' hα hα') ht h_loc_16547]
  have hsplit : ∫ v in Ioi 0, (truncated_weighted_sum a (rexp v) * rexp (-v) - α) *
      (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v) =
      (∫ v in Ioi 0, truncated_weighted_sum a (rexp v) * rexp (-v) *
        (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v)) -
      ∫ v in Ioi 0, α * (continuous_cutoff (Real.log x) v - continuous_cutoff (Real.log x') v) := by
    rw [← integral_sub sublattice_degree_inequalities two_mul_I_ne_zero]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, integral_cutoff_sub ht h_loc_16547, house_zero_2,
    cutoff_mul_truncated_sum ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end com_125
