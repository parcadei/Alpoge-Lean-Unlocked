module
public import P.SplittingIndexBounds_M15985

@[expose] public section

noncomputable section
namespace com_125.analytic_differentiability_condition_24

open scoped BigOperators

variable {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace FiniteNaturalSet

theorem coordinate_slack_eq_half_gap : absolute_constant al normalized_coordinate_ratio = (1 - max (recursive_weight_bound al normalized_coordinate_ratio) 0) / 2 := by
  unfold absolute_constant recursive_weight_bound
  rcases le_total (2 * al - 1 - 2 * normalized_coordinate_ratio) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + normalized_coordinate_ratio := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + normalized_coordinate_ratio ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem parameter_sequence_nonneg (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : 0 ≤ T e al normalized_coordinate_ratio ω i := by
  cases i with
  | zero =>
    have h1 := h.exists_uniform_power_bound_1
    have h2 := h.ratio_pos_1
    have h3 := h.weight_nonneg_4 0
    have h4 := h.linear_count_le_log_cube
    simp only [T, absolute_constant, exists_rational_intertwiner_of_weight_vanishing]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem cubic_splitting_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : T e al normalized_coordinate_ratio ω i ≤ (1 - max (recursive_weight_bound al normalized_coordinate_ratio) 0) / 2 := by
  rw [← coordinate_slack_eq_half_gap]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((parameter_sequence_nonneg h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem coordinate_ratio_succ (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    T e al normalized_coordinate_ratio ω (i + 1) = max 0 (min (T e al normalized_coordinate_ratio ω i) (T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := cubic_splitting_bound h i
  have hs := h.exists_square_configuration i
  have key : min (T e al normalized_coordinate_ratio ω i) (T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - exists_rational_intertwiner_of_weight_vanishing e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold exists_rational_intertwiner_of_weight_vanishing at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem normalized_ratio_succ_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : T e al normalized_coordinate_ratio ω (i + 1) ≤ T e al normalized_coordinate_ratio ω i := by
  rw [coordinate_ratio_succ h]
  exact max_le (parameter_sequence_nonneg h i) (min_le_left _ _)

theorem integral_lift_le_threshold (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    0 ≤ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i ∧ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i ≤ T e al normalized_coordinate_ratio ω i := by
  have h0 := parameter_sequence_nonneg h i
  unfold exists_integral_lift_of_integer
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.ratio_pos_1.le, min_le_left _ _⟩

theorem integral_lift_eq_zero (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) {i : ℕ} (hi : T e al normalized_coordinate_ratio ω i = 0) : exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i = 0 := by
  have := integral_lift_le_threshold h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem cubic_height_recurrence (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    q e al normalized_coordinate_ratio ω n i = exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i + T e al normalized_coordinate_ratio ω (i + 1) + q e al normalized_coordinate_ratio ω n (i + 1) := by
  unfold q
  by_cases combine_arithmetic_bounds : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, combine_arithmetic_bounds⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al normalized_coordinate_ratio ω (i + 1) = 0 := (antitone_and_eventually_zero h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, integral_lift_eq_zero h hT]
    ring

theorem splitting_height_term_nonneg (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : 0 ≤ q e al normalized_coordinate_ratio ω n i := by
  unfold q
  exact add_nonneg (integral_lift_le_threshold h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (parameter_sequence_nonneg h l) (integral_lift_le_threshold h l).1)

theorem quotient_zero_of_total_zero (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) {j : ℕ} (hj : T e al normalized_coordinate_ratio ω j = 0) : q e al normalized_coordinate_ratio ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al normalized_coordinate_ratio ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (normalized_ratio_succ_le h) hl).trans hj.le) (parameter_sequence_nonneg h l)
  unfold q
  rw [integral_lift_eq_zero h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, integral_lift_eq_zero h (hz l hl.1.le), add_zero], add_zero]

theorem projection_coloring_eq (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i = q e al normalized_coordinate_ratio ω n (i + 1) + T e al normalized_coordinate_ratio ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al normalized_coordinate_ratio ω i - T e al normalized_coordinate_ratio ω (i + 1)) / 2 := by
  unfold mul_volume_ball_le_lintegral_of_circle_average a' c' p local_component_lifting
  rw [cubic_height_recurrence h i]
  ring

theorem coordinate_ratio_step_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : c' e al normalized_coordinate_ratio ω n i ≤ a' e al normalized_coordinate_ratio ω n (i + 1) := by
  have hT := cubic_splitting_bound h i
  have hT' := cubic_splitting_bound h (i + 1)
  have hs := h.exists_square_configuration i
  unfold a' c' p local_component_lifting
  rw [cubic_height_recurrence h i]
  linarith

theorem projection_coordinate_eq (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : evaluate_siegel_family e al normalized_coordinate_ratio ω n i = mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := by
  have := coordinate_ratio_step_le h i
  have hle : c' e al normalized_coordinate_ratio ω n i ≤ mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := by
    unfold mul_volume_ball_le_lintegral_of_circle_average
    linarith
  unfold evaluate_siegel_family
  exact max_eq_right hle

theorem running_minimum_succ_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : running_minimum e al normalized_coordinate_ratio ω n (i + 1) = mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := by
  have := coordinate_ratio_step_le h i
  have hle : mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i ≤ a' e al normalized_coordinate_ratio ω n (i + 1) := by
    unfold mul_volume_ball_le_lintegral_of_circle_average
    linarith
  simp only [running_minimum]
  exact min_eq_right hle

theorem initial_weight_eq_index_weight (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    max (mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i - exists_rational_intertwiner_of_weight_vanishing e) 0 = index_weight_2 e al normalized_coordinate_ratio ω n i := by
  have hsucc := coordinate_ratio_succ h i
  have h0 := parameter_sequence_nonneg h i
  have tangent_size_one_of_height_axioms := splitting_height_term_nonneg h (i + 1)
  rw [projection_coloring_eq h i]
  unfold index_weight_2 index_scale RealMeasure_1.adjusted_scale_bound exists_rational_intertwiner_of_weight_vanishing
  rw [cubic_height_recurrence h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al normalized_coordinate_ratio ω (i + 1) = T e al normalized_coordinate_ratio ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al normalized_coordinate_ratio ω i ≤ T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al normalized_coordinate_ratio ω (i + 1) = T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e ≤ T e al normalized_coordinate_ratio ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al normalized_coordinate_ratio ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e ≤ T e al normalized_coordinate_ratio ω i),
          max_eq_left ht.le]
      rw [hT, quotient_zero_of_total_zero h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem index_weight_succ_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : index_weight e al normalized_coordinate_ratio ω n (i + 1) = index_weight_2 e al normalized_coordinate_ratio ω n i := by
  unfold index_weight index_weight_2 p local_component_lifting variable_degree_and_coeff_sum_le index_scale RealMeasure_1.function_adjusted_bound RealMeasure_1.adjusted_scale_bound RealMeasure_1.weighted_sequence_term
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, cubic_height_recurrence h i]
  ring

theorem coordinate_coloring_comparison (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : 1 / 2 ≤ mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := by
  rw [projection_coloring_eq h i]
  have := splitting_height_term_nonneg h (i + 1)
  have := parameter_sequence_nonneg h (i + 1)
  have := normalized_ratio_succ_le h i
  have := h.weight_nonneg_4 i
  have := h.weight_nonneg_4 (i + 1)
  linarith

theorem coordinate_coloring_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n (i + 1) ≤ mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := by
  rw [projection_coloring_eq h i, projection_coloring_eq h (i + 1), cubic_height_recurrence h (i + 1)]
  have := (integral_lift_le_threshold h (i + 1)).1
  have := parameter_sequence_nonneg h i
  have := parameter_sequence_nonneg h (i + 1 + 1)
  have := h.separator_swap (show i ≤ i + 1 + 1 by omega)
  linarith

theorem initial_coordinate_lower_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) : mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n 0 ≤ a' e al normalized_coordinate_ratio ω n 0 := by
  have := (integral_lift_le_threshold h 0).1
  have := parameter_sequence_nonneg h (0 + 1)
  have := cubic_splitting_bound h 0
  have := le_max_right (recursive_weight_bound al normalized_coordinate_ratio) 0
  have := h.separator_swap (Nat.zero_le (0 + 1))
  unfold mul_volume_ball_le_lintegral_of_circle_average a' c' p local_component_lifting
  rw [cubic_height_recurrence h 0]
  linarith

end FiniteNaturalSet

end com_125.analytic_differentiability_condition_24
