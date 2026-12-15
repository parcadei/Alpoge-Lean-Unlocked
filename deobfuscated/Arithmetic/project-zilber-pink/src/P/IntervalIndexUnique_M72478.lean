module

public import P.RationalUltrascale_M24752
public import P.ExistsUniformWeightPowerBound_M38826
public import P.LocalExponentSumSubCorrection_M52190

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MeasureTheory

def ball_scale_weight (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def rank_one_scale_bound (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal) * (g.tendsto_centered_value_log i).indicator 1 μ

private theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem sum_interval_indicators_eq_coeff {R : Type*} [Semiring R] {g : FiniteSetWithZeroAndFinset} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log j) :
    ∑ i ∈ Finset.range g.K, c i * (g.tendsto_centered_value_log i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.tendsto_centered_value_log i := fun h => hij (interval_index_unique_1 h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem indicator_sum_eq_zero_outside {R : Type*} [Semiring R] {g : FiniteSetWithZeroAndFinset} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ∑ i ∈ Finset.range g.K, c i * (g.tendsto_centered_value_log i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem ball_scale_weight_nonneg_1 (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ ball_scale_weight g S hi s P i := by
  unfold ball_scale_weight
  split_ifs
  · exact le_min (mul_pos g.beta_condition (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem multiplicity_mul_ball_weight_le (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * ball_scale_weight g S hi s P i ≤ s := by
  unfold ball_scale_weight
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem exists_compatible_ball_bound (n : ℕ) (g : FiniteSetWithZeroAndFinset) (P : Nat.Primes) (S : ValuativeRankOneBounds g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s fin_100 : ℝ} (hs : 0 ≤ s) (h_measurable_7 : s ≤ fin_100) (k : ℕ) :
    nonnegative_function_family_bound n (rank_one_scale_bound g S hi s P fin_100 k) ∧ g.is_ball_bound (rank_one_scale_bound g S hi s P fin_100 k) ∧
      ∀ m μ, rank_one_scale_bound g S hi s P fin_100 k m μ ≤ 1 := by
  have h_le_7560 : 0 ≤ fin_100 := hs.trans h_measurable_7
  have hle : ∀ m μ, rank_one_scale_bound g S hi s P fin_100 k m μ ≤ 1 := by
    intro m μ
    have h_loc_16179 : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ h_le_7560
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i
          ≤ S.f i * ball_scale_weight g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (ball_scale_weight_nonneg_1 g S hi hs P i)
        _ ≤ s := multiplicity_mul_ball_weight_le g S hi hs P i
        _ ≤ fin_100 := h_measurable_7
    unfold rank_one_scale_bound
    by_cases h : ∃ j < g.K, μ ∈ g.tendsto_centered_value_log j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [sum_interval_indicators_eq_coeff (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal))
        hj hμ]
      exact h_loc_16179 j
    · push Not at h
      rw [indicator_sum_eq_zero_outside _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i h_loc_21171 μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold rank_one_scale_bound
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log]; exact measurableSet_Ioc))
  · unfold rank_one_scale_bound
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ h_le_7560))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (ball_scale_weight_nonneg_1 g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold rank_one_scale_bound
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold rank_one_scale_bound
    rw [sum_interval_indicators_eq_coeff (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal))
        h_loc_21171 hμ,
      sum_interval_indicators_eq_coeff (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal))
        h_loc_21171 hμ']
  · unfold rank_one_scale_bound
    exact indicator_sum_eq_zero_outside _ h

theorem rank_one_scale_bound_mul (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi : ℝ) (P : ℕ) {s fin_100 : ℝ} (hs : 0 ≤ s)
    (h_measurable_7 : 0 < fin_100) (k m : ℕ) (μ : ℝ) :
    (s / fin_100).toNNReal * rank_one_scale_bound g S hi s P s k m μ = rank_one_scale_bound g S hi s P fin_100 k m μ := by
  unfold rank_one_scale_bound
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : ball_scale_weight g S hi 0 P i = 0 := by
      unfold ball_scale_weight
      split_ifs
      · simp [min_eq_right (mul_pos g.beta_condition (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs h_measurable_7.le)]
    congr 1
    field_simp

end com_125
