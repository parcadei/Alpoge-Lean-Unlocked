module

public import P.FinitePolynomialSystemEstimate_M66763

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

theorem exponential_radius_mono (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.inv_sq_pos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_condition.le

theorem disjoint_ball_intervals (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exponential_radius_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exponential_radius_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem concatenate_intervals_apply_1 {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (m : ℕ) :
    s.concatenate_intervals m μ = if m < s.f i then s.φ i else 0 := by
  unfold ValuativeRankOneBounds.concatenate_intervals
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i' := fun h' => Set.disjoint_left.1 (disjoint_ball_intervals g eva_108) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem concatenate_eq_zero_of_not_mem {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (m : ℕ) :
    s.concatenate_intervals m μ = 0 := by
  unfold ValuativeRankOneBounds.concatenate_intervals
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem concatenate_intervals_le_one_1 {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) (m : ℕ) (μ : ℝ) : s.concatenate_intervals m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [concatenate_intervals_apply_1 s hi hμ]
    split_ifs
    · exact s.pointwise_le i
    · exact zero_le_one
  · push_neg at h
    rw [concatenate_eq_zero_of_not_mem s h]
    exact zero_le_one

theorem concatenate_intervals_bound {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : nonnegative_function_family_bound n s.concatenate_intervals := by
  refine ⟨fun m => ?_, ⟨1, concatenate_intervals_le_one_1 s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.tendsto_centered_value_log i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [ValuativeRankOneBounds.concatenate_intervals, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem concatenate_intervals_is_ball_bound {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) : g.is_ball_bound s.concatenate_intervals := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => concatenate_eq_zero_of_not_mem s hμ m⟩
  rw [concatenate_intervals_apply_1 s hi hμ, concatenate_intervals_apply_1 s hi hμ']

theorem indicator_lt_mono {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem indicator_succ_lt_le {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem galois_condition_of_measure (h : galois_field_measure_condition) : galois_number_field_condition_4 := by
  obtain ⟨c, hc⟩ := finite_polynomial_system_estimate h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L combine_arithmetic_bounds hout hL N _ h_arg_11094 h_arg_10458 _ _ _ _ X T₀ T₁ h_mem_2028 h_loc_22292
    h_loc_369 Alg_100 _ U hU hU₀ hU₁ hQb hE hN hN' u u' h_ne_zero_489 hu hu' V₀ V₀' h_ne_zero_1096 h_arg_4087 hp hp' x x' hx hx'
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have h_linIndep_45 : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [combine_arithmetic_bounds i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_loc_12016 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    exponential_radius_mono g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := exponential_radius_mono g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have spe_100 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_loc_12721 : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have h_exists_36 : ∀ m μ, (S (some (.inr j))).concatenate_intervals m μ ≤ (S none).concatenate_intervals m μ ∧
      (S none).concatenate_intervals (m + 1) μ ≤ (S (some (.inr j))).concatenate_intervals m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      have key : ∀ (s : ValuativeRankOneBounds g) (m : ℕ), s.concatenate_intervals m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => concatenate_intervals_apply_1 s hi h_loc_12518 m
      simp only [key, hφ]
      exact ⟨indicator_lt_mono (h_linIndep_45 i).1, indicator_succ_lt_le (h_linIndep_45 i).2⟩
    · push_neg at hμ
      simp only [concatenate_eq_zero_of_not_mem _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).concatenate_intervals m μ : ℝ) - (S (some (.inr j))).concatenate_intervals m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).concatenate_intervals m μ : ℝ) - (S (some (.inr j))).concatenate_intervals m μ) ∧
        g.β * (((S none).concatenate_intervals m μ : ℝ) - (S (some (.inr j))).concatenate_intervals m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      have key : ∀ (s : ValuativeRankOneBounds g) (m : ℕ), s.concatenate_intervals m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => concatenate_intervals_apply_1 s hi h_loc_12518 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := combine_arithmetic_bounds i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra eva_108
          rcases Nat.lt_or_gt_of_ne eva_108 with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_loc_12518.1
        have h_le_8774 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_loc_12518.2
        have e1 := exponential_radius_mono g (show min l g.K ≤ i by omega)
        have e2 := exponential_radius_mono g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have spe_100 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le polynomial_relation_iff, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [concatenate_eq_zero_of_not_mem _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).concatenate_intervals) (fun α => concatenate_intervals_bound (S α) (hf α))
    (fun α => concatenate_intervals_is_ball_bound (S α)) (fun α => concatenate_intervals_le_one_1 (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le polynomial_relation_iff) hlo h_loc_12016 hhi h_loc_12721 h_exists_36 hdiff N h_arg_11094 h_arg_10458 X T₀ T₁ h_mem_2028 h_loc_22292 h_loc_369 Alg_100 U hU
    hU₀ hU₁ hQb hE hN hN' u u' h_ne_zero_489 hu hu' V₀ V₀' h_ne_zero_1096 h_arg_4087 hp hp' x x' hx hx'

end com_125
