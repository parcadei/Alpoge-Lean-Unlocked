module
public import P.CubicSplittingHeightBounds_M52367
public import P.NumberFieldCoordinateConditions_M14197

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.FiniteCounting_4
open com_125.analytic_differentiability_condition_24

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem cubic_index_add_three_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.measure_eq_of_bound
  have h2 : 0 < 1 / (2 * e) := by have := H.ramification_index_pos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem term_eq_zero_of_ge (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.T e x y w i = 0 :=
  (analytic_differentiability_condition_24.antitone_and_eventually_zero H).2 i (by omega)

theorem integral_lift_eq_zero_of_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.exists_integral_lift_of_integer e x y w i = 0 := by
  unfold analytic_differentiability_condition_24.exists_integral_lift_of_integer
  rw [term_eq_zero_of_ge H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.ratio_pos_1.le

theorem scalar_eq_zero_of_zero_map (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.q e x y w n i = 0 := by
  unfold analytic_differentiability_condition_24.q
  rw [integral_lift_eq_zero_of_le H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem profile_eq_zero_of_ge (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.p e x y w n i = 0 := by
  unfold analytic_differentiability_condition_24.p analytic_differentiability_condition_24.local_component_lifting
  rw [scalar_eq_zero_of_zero_map H hi, integral_lift_eq_zero_of_le H hi, term_eq_zero_of_ge H hi]
  norm_num

theorem adjusted_function_eq_zero (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : RealMeasure_1.function_adjusted_bound γ e w i = 0 := by
  unfold RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem adjusted_scale_eq_zero (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : RealMeasure_1.adjusted_scale_bound e w i = 0 := by
  unfold RealMeasure_1.adjusted_scale_bound
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem adjusted_function_succ_le (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    RealMeasure_1.function_adjusted_bound γ e w (i + 1) ≤ RealMeasure_1.function_adjusted_bound γ e w i := by
  have h1 : RealMeasure_1.weighted_sequence_term γ w (i + 1) = w i := by
    unfold RealMeasure_1.weighted_sequence_term
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ RealMeasure_1.weighted_sequence_term γ w i := by
    unfold RealMeasure_1.weighted_sequence_term
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold RealMeasure_1.function_adjusted_bound
  exact max_le_max (by linarith) le_rfl

theorem adjusted_scale_succ_le (hw : Antitone w) (i : ℕ) : RealMeasure_1.adjusted_scale_bound e w (i + 1) ≤ RealMeasure_1.adjusted_scale_bound e w i := by
  unfold RealMeasure_1.adjusted_scale_bound
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem adjusted_bound_le (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    RealMeasure_1.function_adjusted_bound γ e w i ≤ S + 1 := by
  have h1 : RealMeasure_1.weighted_sequence_term γ w i ≤ S + 1 := by
    unfold RealMeasure_1.weighted_sequence_term
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold RealMeasure_1.function_adjusted_bound
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem adjusted_scale_bound_le (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    RealMeasure_1.adjusted_scale_bound e w i ≤ S + 1 := by
  unfold RealMeasure_1.adjusted_scale_bound
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem degree_coeff_sum_eq_zero (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e x y w i = 0 :=
  adjusted_function_eq_zero _ H.ramification_index_pos H.period_product_eq_zero_of_commute (cubic_index_add_three_le H) hi

theorem index_scale_eq_zero (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.index_scale e w i = 0 :=
  adjusted_scale_eq_zero H.ramification_index_pos H.period_product_eq_zero_of_commute (cubic_index_add_three_le H) hi

theorem index_weight_eq_zero_of_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.index_weight e x y w n i = 0 := by
  unfold analytic_differentiability_condition_24.index_weight
  rw [profile_eq_zero_of_ge H hi, degree_coeff_sum_eq_zero H hi, integral_lift_eq_zero_of_le H hi]
  norm_num

theorem second_index_weight_eq_zero_of_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : n ≤ i) : analytic_differentiability_condition_24.index_weight_2 e x y w n i = 0 := by
  unfold analytic_differentiability_condition_24.index_weight_2
  rw [scalar_eq_zero_of_zero_map H hi, index_scale_eq_zero H hi, integral_lift_eq_zero_of_le H hi]
  norm_num

theorem profile_succ_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    analytic_differentiability_condition_24.p e x y w n (i + 1) ≤ analytic_differentiability_condition_24.p e x y w n i :=
  (analytic_differentiability_condition_24.splitting_index_bounds H i).2.2.2.trans (analytic_differentiability_condition_24.splitting_index_bounds H i).2.1

theorem cubic_height_recurrence (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    analytic_differentiability_condition_24.q e x y w n (i + 1) ≤ analytic_differentiability_condition_24.q e x y w n i :=
  (analytic_differentiability_condition_24.splitting_index_bounds H (i + 1)).2.1.trans (analytic_differentiability_condition_24.splitting_index_bounds H i).2.2.2

theorem running_minimum_succ_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    analytic_differentiability_condition_24.running_minimum e x y w n (i + 1) ≤ analytic_differentiability_condition_24.running_minimum e x y w n i :=
  (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i (by omega)).2.2.2.trans (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i (by omega)).2.2.1

theorem siegel_value_succ_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    analytic_differentiability_condition_24.evaluate_siegel_family e x y w n (i + 1) ≤ analytic_differentiability_condition_24.evaluate_siegel_family e x y w n i :=
  (analytic_differentiability_condition_24.cubic_splitting_height_bounds H (i + 1) hi).2.2.1.trans (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i (by omega)).2.2.2

theorem adjusted_sequence_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    analytic_differentiability_condition_24.a' e x y w n i ≤ S + 1 + n := by
  have h := analytic_differentiability_condition_24.splitting_index_bounds H i
  unfold analytic_differentiability_condition_24.a'
  linarith [hS i]

theorem running_minimum_le (i : ℕ) : analytic_differentiability_condition_24.running_minimum e x y w n i ≤ analytic_differentiability_condition_24.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem splitting_height_bound (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.weight_nonneg_4 0, hS 0]

theorem weight_bound_plus_successor_nonnegative (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.weight_nonneg_4 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem running_minimum_le_1 (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    analytic_differentiability_condition_24.running_minimum e x y w n i ≤ S + 1 + n :=
  (running_minimum_le i).trans (adjusted_sequence_le H hS i)

theorem index_weight_succ_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    analytic_differentiability_condition_24.index_weight e x y w n (i + 1) ≤ max (analytic_differentiability_condition_24.index_weight e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (analytic_differentiability_condition_24.initial_weight_eq H (i + 1) hi).1, ← (analytic_differentiability_condition_24.initial_weight_eq H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (running_minimum_succ_le H hi) _) le_rfl)
  · rw [index_weight_eq_zero_of_le H hi]
    exact le_max_right _ _

theorem index_weight_succ_le_max (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    analytic_differentiability_condition_24.index_weight_2 e x y w n (i + 1) ≤ max (analytic_differentiability_condition_24.index_weight_2 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (analytic_differentiability_condition_24.initial_weight_eq H (i + 1) hi).2, ← (analytic_differentiability_condition_24.initial_weight_eq H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (siegel_value_succ_le H hi) _) le_rfl)
  · rw [second_index_weight_eq_zero_of_le H hi]
    exact le_max_right _ _

theorem index_weight_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    analytic_differentiability_condition_24.index_weight e x y w n i ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (analytic_differentiability_condition_24.initial_weight_eq H i hi).1]
    have h1 := running_minimum_le_1 H hS i
    unfold analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing
    exact max_le (by linarith [H.ramification_index_pos]) (weight_bound_plus_successor_nonnegative H hS)
  · rw [index_weight_eq_zero_of_le H hi]
    exact weight_bound_plus_successor_nonnegative H hS

theorem secondary_index_weight_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    analytic_differentiability_condition_24.index_weight_2 e x y w n i ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (analytic_differentiability_condition_24.initial_weight_eq H i hi).2]
    have h1 := running_minimum_le_1 H hS i
    have h2 := (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi).2.2.1
    unfold analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing
    exact max_le (by linarith [H.ramification_index_pos]) (weight_bound_plus_successor_nonnegative H hS)
  · rw [second_index_weight_eq_zero_of_le H hi]
    exact weight_bound_plus_successor_nonnegative H hS

theorem truncated_running_minimum_succ (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then analytic_differentiability_condition_24.running_minimum e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then analytic_differentiability_condition_24.running_minimum e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [running_minimum_succ_le H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem truncated_siegel_family_succ (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then analytic_differentiability_condition_24.evaluate_siegel_family e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then analytic_differentiability_condition_24.evaluate_siegel_family e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [siegel_value_succ_le H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem exists_supported_derivation_remainder (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then analytic_differentiability_condition_24.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then analytic_differentiability_condition_24.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold analytic_differentiability_condition_24.c'
    exact le_max_of_le_left (by linarith [profile_succ_le H i, H.separator_swap (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem truncated_coefficient_succ (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then analytic_differentiability_condition_24.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then analytic_differentiability_condition_24.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold analytic_differentiability_condition_24.a'
    exact le_max_of_le_left (by linarith [cubic_height_recurrence H i, H.separator_swap (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem shifted_running_min_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then analytic_differentiability_condition_24.running_minimum e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  split_ifs with hi
  · linarith [running_minimum_le_1 H hS i]
  · exact weight_bound_plus_successor_nonnegative H hS

theorem shifted_siegel_value_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then analytic_differentiability_condition_24.evaluate_siegel_family e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  split_ifs with hi
  · linarith [running_minimum_le_1 H hS i, (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi).2.2.1]
  · exact weight_bound_plus_successor_nonnegative H hS

theorem truncated_cubic_coefficient_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then analytic_differentiability_condition_24.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  split_ifs with hi
  · unfold analytic_differentiability_condition_24.c'
    linarith [hS i, (analytic_differentiability_condition_24.splitting_index_bounds H i).2.2.1]
  · exact weight_bound_plus_successor_nonnegative H hS

theorem truncated_coefficient_le (H : analytic_differentiability_condition_24.CubicSplittingHeightData e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then analytic_differentiability_condition_24.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := splitting_height_bound H hS
  split_ifs with hi
  · exact adjusted_sequence_le H hS i
  · exact weight_bound_plus_successor_nonnegative H hS

end Point

end com_125.FiniteCounting_4
