module
public import P.SplittingIndexBounds_M15985
import P.DEqLocalComponentAddTwoMulLiftAddSub_M54570

@[expose] public section

noncomputable section
namespace com_125.analytic_differentiability_condition_24

open scoped BigOperators

variable {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem cubic_splitting_height_bounds (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ running_minimum e al normalized_coordinate_ratio ω n i ∧ 1 / 2 ≤ evaluate_siegel_family e al normalized_coordinate_ratio ω n i ∧ evaluate_siegel_family e al normalized_coordinate_ratio ω n i ≤ running_minimum e al normalized_coordinate_ratio ω n i ∧
      running_minimum e al normalized_coordinate_ratio ω n (i + 1) ≤ evaluate_siegel_family e al normalized_coordinate_ratio ω n i := by
  have hY : evaluate_siegel_family e al normalized_coordinate_ratio ω n i = mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i := FiniteNaturalSet.projection_coordinate_eq h i
  have hXY : evaluate_siegel_family e al normalized_coordinate_ratio ω n i ≤ running_minimum e al normalized_coordinate_ratio ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [running_minimum]
      exact FiniteNaturalSet.initial_coordinate_lower_bound h
    | succ j =>
      rw [FiniteNaturalSet.running_minimum_succ_le h j]
      exact FiniteNaturalSet.coordinate_coloring_bound h j
  have hm := FiniteNaturalSet.coordinate_coloring_comparison h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (FiniteNaturalSet.running_minimum_succ_le h i).le.trans hY.ge⟩

theorem running_minimum_self (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) : running_minimum e al normalized_coordinate_ratio ω n n = 1 / 2 := by
  have hn := h.measure_eq_of_bound
  have he := h.ramification_index_pos
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al normalized_coordinate_ratio ω m = 0 := (antitone_and_eventually_zero h).2 m (by omega)
  have h_loc_13331 : T e al normalized_coordinate_ratio ω (m + 1) = 0 := (antitone_and_eventually_zero h).2 (m + 1) (by omega)
  rw [FiniteNaturalSet.running_minimum_succ_le h m, FiniteNaturalSet.projection_coloring_eq h m, hTm, h_loc_13331, FiniteNaturalSet.quotient_zero_of_total_zero h h_loc_13331, h.period_product_eq_zero_of_commute m (by omega),
    h.period_product_eq_zero_of_commute (m + 1) (by omega)]
  norm_num

theorem initial_weight_eq (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : i < n) :
    max (running_minimum e al normalized_coordinate_ratio ω n i - exists_rational_intertwiner_of_weight_vanishing e) 0 = index_weight e al normalized_coordinate_ratio ω n i ∧ max (evaluate_siegel_family e al normalized_coordinate_ratio ω n i - exists_rational_intertwiner_of_weight_vanishing e) 0 = index_weight_2 e al normalized_coordinate_ratio ω n i := by
  refine ⟨?_, by rw [FiniteNaturalSet.projection_coordinate_eq h i]; exact FiniteNaturalSet.initial_weight_eq_index_weight h i⟩
  cases i with
  | zero =>
    simp only [running_minimum]
    exact FiniteNaturalSet.initial_index_weight_bound h
  | succ j => rw [FiniteNaturalSet.running_minimum_succ_le h j, FiniteNaturalSet.initial_weight_eq_index_weight h j, FiniteNaturalSet.index_weight_succ_le h j]

theorem differential_pair_mem (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al normalized_coordinate_ratio ω n i ∧ d e al normalized_coordinate_ratio ω n i ≤ 1 := by
  rw [FiniteNaturalSet.d_eq_local_component_add_two_mul_lift_add_sub]
  have hk := FiniteNaturalSet.integral_lift_le_threshold h i
  have hT := FiniteNaturalSet.cubic_splitting_bound h i
  have hb := (succ_coordinate_bound_le_index_scale h i).1
  have hs := (recursive_weight_max_mem_unit_interval h i).1
  unfold local_component_lifting
  constructor <;> linarith

theorem local_component_at_zero_1 (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al normalized_coordinate_ratio ω n i) r - d e al normalized_coordinate_ratio ω n i - 2 * normalized_coordinate_ratio) 0 =
      local_component_lifting e al normalized_coordinate_ratio ω i + variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i := by
  have hd := differential_pair_mem h i hi
  have stable_subspace_of_commuting_span : min (d e al normalized_coordinate_ratio ω n i) r = min (d e al normalized_coordinate_ratio ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have dependent_of_height_axioms : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans dependent_of_height_axioms.ge)).symm
  rw [stable_subspace_of_commuting_span, (FiniteNaturalSet.invariant_pair_approximation_estimate_2 h i hd.2).1]
  ring

theorem normalized_ratio_distance_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < local_component_lifting e al normalized_coordinate_ratio ω i) :
    exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i = normalized_coordinate_ratio ∧ d e al normalized_coordinate_ratio ω n i ≤ al :=
  (FiniteNaturalSet.invariant_pair_approximation_estimate_2 h i (differential_pair_mem h i hi).2).2 ht

end com_125.analytic_differentiability_condition_24
