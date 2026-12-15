module
public import P.LocalExponentSumSubCorrection_M52190

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102

def FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices (g : FiniteSetWithZeroAndFinset) (i₀ i₁ : ℕ) : ValuativeRankOneBounds g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  pointwise_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def Tow_100.rank_one_bounds_1 {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) (iA : ℕ) : ValuativeRankOneBounds g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.linear_functional_bound_of_thresholds i else 0
  pointwise_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem FiniteSetWithZeroAndFinset.scale_intervals_disjoint (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (h : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.inv_sq_pos.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_condition.le
  linarith [hx.2, hx'.1]

theorem FiniteSetWithZeroAndFinset.sum_indicator_eq_single (g : FiniteSetWithZeroAndFinset) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.tendsto_centered_value_log i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.tendsto_centered_value_log b := fun h' => Set.disjoint_left.mp (g.scale_intervals_disjoint hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem FiniteSetWithZeroAndFinset.sum_centered_indicators_eq_zero (g : FiniteSetWithZeroAndFinset) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.tendsto_centered_value_log i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem FiniteSetWithZeroAndFinset.concatenate_eq_ball_pair_weight (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.rank_one_bounds_of_indices i₀ i₁).concatenate_intervals = g.ball_pair_weight i₀ i₁ := by
  funext m μ
  simp only [ValuativeRankOneBounds.concatenate_intervals, FiniteSetWithZeroAndFinset.ball_pair_weight, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem Tow_100.concatenate_eq_measure_profile {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.rank_one_bounds_1 iA).concatenate_intervals = t.measure_profile iA := by
  funext m μ
  simp only [ValuativeRankOneBounds.concatenate_intervals, Tow_100.measure_profile, Tow_100.rank_one_bounds_1, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.linear_functional_bound_of_thresholds i else 0) then
      (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem ValuativeRankOneBounds.interval_condition_of_affine_relation {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) : g.is_ball_bound S.concatenate_intervals := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.sum_indicator_eq_single (fun i => m < S.f i) S.φ hi hμ).trans
      (g.sum_indicator_eq_single (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.sum_centered_indicators_eq_zero (fun i => m < S.f i) S.φ hμ

theorem ValuativeRankOneBounds.concatenate_intervals_le_one {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (m : ℕ) (μ : ℝ) : S.concatenate_intervals m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.concatenate_intervals m μ = (if m < S.f i then S.φ i else 0) :=
          g.sum_indicator_eq_single (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.pointwise_le i
          · exact zero_le_one
  · push_neg at h
    calc S.concatenate_intervals m μ = 0 := g.sum_centered_indicators_eq_zero (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem ValuativeRankOneBounds.concatenate_intervals_bound_1 {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : nonnegative_function_family_bound n S.concatenate_intervals := by
  refine ⟨fun m => ?_, ⟨1, S.concatenate_intervals_le_one⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold ValuativeRankOneBounds.concatenate_intervals
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold ValuativeRankOneBounds.concatenate_intervals
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold ValuativeRankOneBounds.concatenate_intervals
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem periodic_cutoff_estimate {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {iA is_term_binary_apply : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K) (h1 : ∀ i, iA ≤ i → i < is_term_binary_apply → t.exists_common_period_mod_ideal i = 1)
    (h0 : ∀ i, is_term_binary_apply ≤ i → t.exists_common_period_mod_ideal i = 0) : g.ball_pair_weight iA is_term_binary_apply + t.measure_profile iA = t.measure_profile g.K := by
  funext m μ
  simp only [Pi.add_apply, Tow_100.measure_profile, FiniteSetWithZeroAndFinset.ball_pair_weight]
  rw [← Finset.sum_range_add_sum_Ico _ (h_loc_1265.trans htA), add_comm]
  congr 1
  have h_loc_16055 : ∀ i ∈ Finset.Ico iA g.K, t.linear_functional_bound_of_thresholds i = if i < is_term_binary_apply then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := Finset.mem_Ico.mp hi
    have hz : t.exists_common_period_mod_ideal (i + L) = 0 := t.zero _ (by omega)
    simp only [Tow_100.linear_functional_bound_of_thresholds, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.linear_functional_bound_of_thresholds i then (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < is_term_binary_apply then 1 else 0) then (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [h_loc_16055 i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ h_loc_1265 htA]
  have h_loc_13721 : ∑ i ∈ Finset.Ico is_term_binary_apply g.K,
      (if m < (if i < is_term_binary_apply then 1 else 0) then (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [h_loc_13721, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end com_125
