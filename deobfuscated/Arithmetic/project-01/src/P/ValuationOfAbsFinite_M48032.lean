import P.ValuationChartHypotheses_M05640
import P.EtaleSolutionProductRatio_M81494
set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1
open NumberField Height Real Module HeightOnePrimes

theorem valuation_of_abs_finite : ideal_arithmetic_condition_1 → log_height_le_adelic_height_with_error := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f valuation_det_le_of_span combine_algebra_blocks is_compatible_lie_extension pair_eq_code_of_equality t0 n0 h h' hy
  classical
  choose a ha using log_quadratic_bound cs pair_eq_code_of_equality t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs is_compatible_lie_extension pair_eq_code_of_equality t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos is_compatible_lie_extension b.factorial_pos
  obtain ⟨s₁, h₁⟩ := valuation_comparison_of_transcendental (fun i => f * tendsto_of_flat_valuation_transfer τ i) fun i => mul_ne_zero pair_eq_code_of_equality (exists_dense_bounded_degree_sequence t0 i)
  obtain ⟨s₂, h₂⟩ := valuation_comparison_of_transcendental J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := valuation_comparison_of_transcendental (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := valuation_comparison_of_transcendental (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := prime_parameter_growth_bound (fun i => f * tendsto_of_flat_valuation_transfer τ i) (fun i => mul_ne_zero pair_eq_code_of_equality (exists_dense_bounded_degree_sequence t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * tendsto_of_flat_valuation_transfer τ i) = logHeight (tendsto_of_flat_valuation_transfer τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (tendsto_of_flat_valuation_transfer τ) pair_eq_code_of_equality]
    rfl
  have sl := number_field_log_product_formula_3 M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (exists_exponential_counting_parameters valuation_det_le_of_span combine_algebra_blocks is_compatible_lie_extension) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      w_arith.V.adelic_height J u a a' := by
    rw [w_arith.V.adelic_height, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have add_le_mul_add_div := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at add_le_mul_add_div
      simp only [r2, add_le_mul_add_div, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ factorial_exp_bound_nonneg w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end SmoothHypersurfaces_1.EffectiveForm_1
