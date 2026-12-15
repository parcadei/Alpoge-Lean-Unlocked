module

public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.FullTruncationEqProfile_M10489
public import P.SumSqNormInnerMatrixMulVecEq_M87281
public import P.ExponentialRadiusMono_M74540

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.PrimeDistribution_15

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem index_eq_of_mem_log {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  by_contra eva_108
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.inv_sq_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne eva_108 with h | h
  · exact key h hi hj
  · exact key h hj hi

def shifted_tower_constants (g : FiniteSetWithZeroAndFinset) (l L m : ℕ) (hK : l + L ≤ g.K) : Tow_100 g L where
  exists_common_period_mod_ideal := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem interval_measure_level_le (g : FiniteSetWithZeroAndFinset) (l L m : ℕ) (hK : l + L ≤ g.K) : (shifted_tower_constants g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem interval_measure_apply (g : FiniteSetWithZeroAndFinset) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (shifted_tower_constants g l L m hK).linear_functional_bound_of_thresholds i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem measure_profile_eq_indicator_1 {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.tendsto_centered_value_log i₀)
    (hi : i₀ < n) : t.measure_profile n d μ = if d < t.linear_functional_bound_of_thresholds i₀ then 1 else 0 := by
  unfold Tow_100.measure_profile
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (index_eq_of_mem_log h' hmem)) _
    · rfl

theorem measure_profile_eq_zero_off_support {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.tendsto_centered_value_log i) : t.measure_profile n d μ = 0 := by
  unfold Tow_100.measure_profile
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem exists_prime_window_constant (hS : galois_field_measure_condition) : ∃ cF : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound sc.n η → g.is_ball_bound η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.InvariantPairApproximation sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.InvariantPairApproximation sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : characteristic_locus → ZMod (q₀ ^ k), siegel_uniformization_1 X →
        matrix_family_bilinear_form (J'.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := com_125.filtration_polynomial_data hS (galois_condition_of_measure hS)
  refine ⟨c, ?_⟩
  intro w sc g h_loc_2028 q₀ _ hq h_loc_17165 l L h_loc_18130 h_mem_156 a m hm ha harnack_imaginary_part _ haw k uniform_intermediate_valuation_condition_1 hei_109 height_linear_forms_le h_cont_47
  have height_comparison_of_auxiliary_hypotheses : (shifted_tower_constants g l L m h_loc_18130).n ≤ m := interval_measure_level_le g l L m h_loc_18130
  have h_loc_6097 : ((shifted_tower_constants g l L m h_loc_18130).trunc (shifted_tower_constants g l L m h_loc_18130).n).concatenate_intervals =
      (shifted_tower_constants g l L m h_loc_18130).measure_profile g.K := Tow_100.full_truncation_eq_profile _
  have hIs : nonnegative_function_family_bound sc.n ((shifted_tower_constants g l L m h_loc_18130).trunc (shifted_tower_constants g l L m h_loc_18130).n).concatenate_intervals :=
    Tow_100.trunc_concatenate_intervals_bound _ (height_comparison_of_auxiliary_hypotheses.trans hm)
  have h_mem_1067 : g.is_ball_bound ((shifted_tower_constants g l L m h_loc_18130).trunc (shifted_tower_constants g l L m h_loc_18130).n).concatenate_intervals := by
    rw [h_loc_6097]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => measure_profile_eq_zero_off_support _ hμ⟩
    rw [measure_profile_eq_indicator_1 _ hμ hi, measure_profile_eq_indicator_1 _ hμ' hi]
  have hle : ∀ j μ, ((shifted_tower_constants g l L m h_loc_18130).trunc (shifted_tower_constants g l L m h_loc_18130).n).concatenate_intervals j μ ≤ 1 := by
    intro j μ
    rw [h_loc_6097]
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      rw [measure_profile_eq_indicator_1 _ h_loc_12518 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [measure_profile_eq_zero_off_support _ hμ]
      exact zero_le_one
  have has_independent_restrictions : ∀ j μ, a j μ ≤ ((shifted_tower_constants g l L m h_loc_18130).trunc (shifted_tower_constants g l L m h_loc_18130).n).concatenate_intervals j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, h_loc_15840, h_loc_12518⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have h_loc_21171 : i < g.K := by
        have := (Finset.mem_Ico.mp h_loc_15840).2
        omega
      rw [h_loc_6097, measure_profile_eq_indicator_1 _ h_loc_12518 h_loc_21171, interval_measure_apply, if_pos h_loc_15840, if_pos hjm]
      exact harnack_imaginary_part j μ
  obtain ⟨J⟩ := h_cont_47 _ hIs h_mem_1067 hle
  refine ⟨_, J, has_independent_restrictions, fun X hX => ?_⟩
  exact hc w sc g h_loc_2028 ⟨q₀, hq⟩ h_loc_17165 L (shifted_tower_constants g l L m h_loc_18130) (height_comparison_of_auxiliary_hypotheses.trans hm) h_mem_156 k m height_comparison_of_auxiliary_hypotheses uniform_intermediate_valuation_condition_1 hei_109 height_linear_forms_le J X hX

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.PrimeDistribution_15
