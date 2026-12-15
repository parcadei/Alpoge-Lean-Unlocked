import P.RecursiveBoundWithFourfoldIterate_M63639

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace fixed_degree_log_reduction

private theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem lie_word_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)]

private theorem height_recurrence_le (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem double_exp_le_log_height (h_loc_9611 : recursive_degree_number_field_log_condition) (d L : ℕ) : 2 ^ 2 ^ L ≤ log_height_bound_2 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_loc_9611 d _)

end fixed_degree_log_reduction

open fixed_degree_log_reduction in
theorem fixed_degree_log_reduction_1 : fixed_degree_log_reduction := by
  intro _ hnext h_loc_3218 h_loc_9611 h_le_4076 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_arg_9844 hL h_loc_16384 h_le_2507
  have hrel : bounded_field_coordinates (log_height_bound_2 d L) (log_height_bound_2 d L * height_1 c) (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e) :=
    h_loc_3218 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_arg_9844 (by omega) hL h_loc_16384 h_le_2507
  obtain ⟨h_loc_4366, c', hsz', hst', hs', h_loc_19600⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (double_exp_le_log_height h_loc_9611 d L) hsize) h_arg_9844 hrel
  refine ⟨h_loc_4366, c', by omega, hmono _ _ h_loc_4366 _ _ (h_le_4076 d L) hsz', hst', ?_⟩
  exact h_loc_19600.trans (height_recurrence_le _ d (lie_word_height_nonneg c))

end w_arith.FixedDegree_1
