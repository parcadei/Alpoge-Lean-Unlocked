module
public import P.CubicSplittingBound_M95528

@[expose] public section

noncomputable section
namespace com_125.analytic_differentiability_condition_24

open scoped BigOperators

variable {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace FiniteNaturalSet

theorem initial_index_weight_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) : max (a' e al normalized_coordinate_ratio ω n 0 - exists_rational_intertwiner_of_weight_vanishing e) 0 = index_weight e al normalized_coordinate_ratio ω n 0 := by
  have hq := splitting_height_term_nonneg h 0
  have hw := h.weight_nonneg_4 0
  have he := h.linear_count_le_log_cube
  have hg := le_max_right (recursive_weight_bound al normalized_coordinate_ratio) 0
  have adj_101 : T e al normalized_coordinate_ratio ω 0 = min ((1 - max (recursive_weight_bound al normalized_coordinate_ratio) 0) / 2) (ω 0 + 1 - exists_rational_intertwiner_of_weight_vanishing e) := by
    rw [← coordinate_slack_eq_half_gap]
    rfl
  unfold index_weight p local_component_lifting variable_degree_and_coeff_sum_le RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term
  rw [if_pos rfl, adj_101]
  unfold a' exists_rational_intertwiner_of_weight_vanishing
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al normalized_coordinate_ratio ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (recursive_weight_bound al normalized_coordinate_ratio) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (recursive_weight_bound al normalized_coordinate_ratio) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (recursive_weight_bound al normalized_coordinate_ratio) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (recursive_weight_bound al normalized_coordinate_ratio) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (recursive_weight_bound al normalized_coordinate_ratio) 0 + ω 0) / 2 - e)]
    ring

theorem normalized_coordinate_identity (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hb : index_scale e ω i < variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i) :
    0 < recursive_weight_bound al normalized_coordinate_ratio ∧ T e al normalized_coordinate_ratio ω i = 1 - al + normalized_coordinate_ratio := by
  have hY : 0 ≤ index_scale e ω i := le_max_right _ _
  have hX : 0 < (RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i + ω i) / 2 - e := by
    have h1 : 0 < variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i := hY.trans_lt hb
    unfold variable_degree_and_coeff_sum_le RealMeasure_1.function_adjusted_bound at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i + ω i := by linarith
  have he := h.ramification_index_pos
  have hg : 0 < recursive_weight_bound al normalized_coordinate_ratio := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.exists_square_configuration j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.period_product_eq_zero_of_commute _ (Nat.le_add_left i₀ j)).le)
        (h.weight_nonneg_4 j)
    have hp : RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i = 0 := by
      unfold RealMeasure_1.weighted_sequence_term
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have h_loc_6437 : absolute_constant al normalized_coordinate_ratio = 1 - al + normalized_coordinate_ratio := by
    rw [coordinate_slack_eq_half_gap, max_eq_left hg.le]
    unfold recursive_weight_bound
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - recursive_weight_bound al normalized_coordinate_ratio / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold RealMeasure_1.weighted_sequence_term at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold RealMeasure_1.weighted_sequence_term at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.separator_swap (Nat.zero_le j)
      have := h.separator_swap (Nat.zero_le (j + 1))
      linarith
  have adj_101 : T e al normalized_coordinate_ratio ω 0 = 1 - al + normalized_coordinate_ratio := by
    have h1 : absolute_constant al normalized_coordinate_ratio ≤ ω 0 + 1 - exists_rational_intertwiner_of_weight_vanishing e := by
      rw [h_loc_6437]
      unfold recursive_weight_bound at h0
      unfold exists_rational_intertwiner_of_weight_vanishing
      linarith
    simp only [T]
    rw [min_eq_left h1, h_loc_6437]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold RealMeasure_1.weighted_sequence_term at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.separator_swap (show l ≤ j by omega)
    have := h.separator_swap (show l + 1 ≤ j + 1 by omega)
    linarith
  have szp_100 : ∀ l, l ≤ i → T e al normalized_coordinate_ratio ω l = 1 - al + normalized_coordinate_ratio := by
    intro l
    induction l with
    | zero => exact fun _ => adj_101
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al normalized_coordinate_ratio ω l ≤ T e al normalized_coordinate_ratio ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + normalized_coordinate_ratio := by
        have := h.exists_uniform_power_bound_1
        have := h.ratio_pos_1
        linarith
      rw [coordinate_ratio_succ h l, min_eq_left h1, hc, max_eq_right h2]
  exact szp_100 i le_rfl

theorem d_eq_local_component_add_two_mul_lift_add_sub (i : ℕ) :
    d e al normalized_coordinate_ratio ω n i = local_component_lifting e al normalized_coordinate_ratio ω i + 2 * exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i + (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i) := by
  unfold d index_weight index_weight_2 p
  ring

theorem coordinate_threshold_estimate {T κ τ Δ al normalized_coordinate_ratio g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - normalized_coordinate_ratio < T ∧ κ = T) ∨ (T ≤ al - normalized_coordinate_ratio ∧ κ = min T normalized_coordinate_ratio))
    (h_ne_zero_829 : 0 ≤ Δ) (h_arg_13631 : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * normalized_coordinate_ratio) 0)
    (hT : T ≤ 1 - al + normalized_coordinate_ratio) (h_loc_5352 : 0 < Δ → T = 1 - al + normalized_coordinate_ratio) (hd : τ + 2 * κ + Δ ≤ 1) (dependent_of_height_axioms : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * normalized_coordinate_ratio) 0 = τ + Δ ∧
      (0 < τ → κ = normalized_coordinate_ratio ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have h_le_4907 : τ = 0 := by
      rw [hτ, hk]
      ring
    have h_ne_zero_105 : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have h_loc_10125 : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [h_le_4907]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T normalized_coordinate_ratio with h_mem_894 | h_mem_894
    · have hk' : κ = T := by rw [hk, min_eq_left h_mem_894]
      have h_le_4907 : τ = 0 := by
        rw [hτ, hk']
        ring
      have h_le_5799 : τ + 2 * κ + Δ ≤ al := by
        rcases h_ne_zero_829.lt_or_eq with hp | hz
        · have := h_loc_5352 hp
          linarith
        · rw [h_le_4907, hk', ← hz]
          linarith
      rw [min_eq_left h_le_5799]
      refine ⟨?_, fun ht => absurd ht (by rw [h_le_4907]; exact lt_irrefl 0)⟩
      rcases h_ne_zero_829.lt_or_eq with hp | hz
      · have := h_loc_5352 hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = normalized_coordinate_ratio := by rw [hk, min_eq_right h_mem_894.le]
      have h_le_5799 : τ + 2 * κ + Δ  ≤ al := by
        rcases h_ne_zero_829.lt_or_eq with hp | hz
        · have h1 := h_loc_5352 hp
          have h2 : g = 2 * al      - 1 - 2 * normalized_coordinate_ratio := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left h_le_5799]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', h_le_5799⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem invariant_pair_approximation_estimate_2 (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hd : d e al normalized_coordinate_ratio ω n i ≤ 1) :
    max (2 * min (d e al normalized_coordinate_ratio ω n i) al - d e al normalized_coordinate_ratio ω n i - 2 * normalized_coordinate_ratio) 0 =
        local_component_lifting e al normalized_coordinate_ratio ω i + (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i) ∧
      (0 < local_component_lifting e al normalized_coordinate_ratio ω i → exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i = normalized_coordinate_ratio ∧ d e al normalized_coordinate_ratio ω n i ≤ al) := by
  rw [d_eq_local_component_add_two_mul_lift_add_sub] at hd ⊢
  have hκ : (al - normalized_coordinate_ratio < T e al normalized_coordinate_ratio ω i ∧ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i = T e al normalized_coordinate_ratio ω i) ∨
      (T e al normalized_coordinate_ratio ω i ≤ al - normalized_coordinate_ratio ∧ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i = min (T e al normalized_coordinate_ratio ω i) normalized_coordinate_ratio) := by
    unfold exists_integral_lift_of_integer
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al normalized_coordinate_ratio ω i ≤ 1 - al + normalized_coordinate_ratio := by
    have := cubic_splitting_bound h i
    have := le_max_left (recursive_weight_bound al normalized_coordinate_ratio) 0
    unfold recursive_weight_bound at *
    linarith
  exact coordinate_threshold_estimate rfl hκ (sub_nonneg.mpr (succ_coordinate_bound_le_index_scale h i).1) (recursive_weight_max_mem_unit_interval h i).1 rfl hT
    (fun hp => (normalized_coordinate_identity h i (by linarith)).2) hd h.exists_uniform_power_bound_1

end FiniteNaturalSet

end com_125.analytic_differentiability_condition_24
