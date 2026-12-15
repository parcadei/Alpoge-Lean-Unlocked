module
public import P.ConcatenateIntervalsBound_M60849

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
namespace com_125.Field.Quantitative_1
open com_125

namespace WeightEstimates

theorem one_sub_mul_exp_sub_one_le {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : FiniteSetWithZeroAndFinset) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have exists_square_parameter_configuration := one_sub_mul_exp_sub_one_le (η := g.η) (by linarith [g.scale_eq_4])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.beta_condition (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left exists_square_parameter_configuration hB.le
    nlinarith

theorem interval_endpoint_difference_bound (g : FiniteSetWithZeroAndFinset) {iA is_term_binary_apply : ℕ} (htA : is_term_binary_apply ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (is_term_binary_apply * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (is_term_binary_apply * g.η) ≤ a₂) :
    (g.rank_one_bounds_of_indices iA is_term_binary_apply).local_exponent_sum_sub_correction (g.β * Real.exp (is_term_binary_apply * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA is_term_binary_apply, g.η * (g.β * Real.exp (i * g.η)) := by
  have h_mem_258 : Finset.Ico iA is_term_binary_apply = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < is_term_binary_apply) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [h_mem_258, ValuativeRankOneBounds.local_exponent_sum_sub_correction, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (is_term_binary_apply * g.η) := mul_pos g.beta_condition (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < is_term_binary_apply
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.inv_sq_pos.le)) g.beta_condition.le
    have h_le_980 : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (is_term_binary_apply * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.inv_sq_pos.le)) g.beta_condition.le
    have h_loc_2669 : 3 * (g.β * Real.exp (is_term_binary_apply * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.beta_condition (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos h_loc_2669, if_pos hA]
    simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans h_le_980 ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end WeightEstimates

theorem exp_scale_increment_le (g : FiniteSetWithZeroAndFinset) {iA is_term_binary_apply : ℕ} (htA : is_term_binary_apply ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (is_term_binary_apply * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (is_term_binary_apply * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (is_term_binary_apply * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.rank_one_bounds_of_indices iA is_term_binary_apply).local_exponent_sum_sub_correction (g.β * Real.exp (is_term_binary_apply * g.η)) a₂ Q ∧
      0 ≤ (g.rank_one_bounds_of_indices iA is_term_binary_apply).local_exponent_sum_sub_correction (g.β * Real.exp (is_term_binary_apply * g.η)) a₂ Q := by
  rw [WeightEstimates.interval_endpoint_difference_bound g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA is_term_binary_apply with h | h
    · exact WeightEstimates.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (is_term_binary_apply * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.inv_sq_pos.le)) g.beta_condition.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.scale_eq_4]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.inv_sq_pos.le (mul_nonneg g.beta_condition.le (Real.exp_pos _).le)

end com_125.Field.Quantitative_1
