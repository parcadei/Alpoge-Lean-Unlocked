module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.LocalExponentSumSubCorrection_M52190
public import P.WeightIntegralEqDoubleSum_M09873
public import P.AuxiliarySizeBounds_M63914

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteMeasureEstimates

open com_125 com_125.ContinuousFieldMeasure

abbrev ball_profile (g : FiniteSetWithZeroAndFinset) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  com_125.Cone.pri_103 n fun μ => ∑ i ∈ Finset.range g.K, (g.tendsto_centered_value_log i).indicator 1 μ

theorem indicator_measure_eq_ball_profile (g : FiniteSetWithZeroAndFinset) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = finite_ball_profile g (fun _ => 1) μ := by
  unfold finite_ball_profile
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_indicator_one, one_mul]

theorem unit_ball_profile_idempotent (g : FiniteSetWithZeroAndFinset) (μ : ℝ) :
    finite_ball_profile g (fun _ => 1) μ * finite_ball_profile g (fun _ => 1) μ = finite_ball_profile g (fun _ => 1) μ := by
  unfold finite_ball_profile
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.tendsto_centered_value_log i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.tendsto_centered_value_log i := Set.disjoint_left.1 (disjoint_of_index_ne g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.tendsto_centered_value_log i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem interval_self_comparison (g : FiniteSetWithZeroAndFinset) (n : ℕ) :
    profile_comparison n (ball_profile g n) (ball_profile g n) = n * (g.K * g.η) := by
  unfold profile_comparison
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((ball_profile g n m μ : ℝ≥0) : ℝ) * ball_profile g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((ball_profile g n m μ : ℝ≥0) : ℝ) * ball_profile g n m μ / μ) =
        fun μ => finite_ball_profile g (fun _ => 1) μ / μ := by
      funext μ
      simp only [ball_profile, com_125.Cone.pri_103, if_pos hm']
      rw [indicator_measure_eq_ball_profile, unit_ball_profile_idempotent]
    rw [e, integral_finite_ball_profile_div]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem interval_weight_integral (g : FiniteSetWithZeroAndFinset) (n : ℕ) : weight_family_integral n (ball_profile g n) = n * (g.K * g.η) := by
  unfold weight_family_integral
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((ball_profile g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((ball_profile g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => finite_ball_profile g (fun _ => 1) μ / μ := by
      funext μ
      simp only [ball_profile, com_125.Cone.pri_103, if_pos hm']
      rw [indicator_measure_eq_ball_profile]
    rw [e, integral_finite_ball_profile_div]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def ball_tower_constants (g : FiniteSetWithZeroAndFinset) (n : ℕ) : Tow_100 g g.K where
  exists_common_period_mod_ideal := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem truncation_length_le (g : FiniteSetWithZeroAndFinset) (n : ℕ) : (ball_tower_constants g n).n ≤ n := by
  unfold Tow_100.n ball_tower_constants
  try dsimp only
  split_ifs <;> omega

theorem truncation_terminal_value (g : FiniteSetWithZeroAndFinset) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((ball_tower_constants g n).trunc (ball_tower_constants g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem concatenate_grid_intervals (g : FiniteSetWithZeroAndFinset) (n : ℕ) :
    ((ball_tower_constants g n).trunc (ball_tower_constants g n).n).concatenate_intervals = ball_profile g n := by
  funext m μ
  rw [show ((ball_tower_constants g n).trunc (ball_tower_constants g n).n).concatenate_intervals m μ = ∑ i ∈ Finset.range g.K,
      if m < ((ball_tower_constants g n).trunc (ball_tower_constants g n).n).f i then 1 * (g.tendsto_centered_value_log i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [ball_profile, com_125.Cone.pri_103, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [truncation_terminal_value g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [ball_profile, com_125.Cone.pri_103, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [truncation_terminal_value g n (Finset.mem_range.1 hi), if_neg hmn]

end ExtendedRiemannHypothesis_1.Filter.FiniteMeasureEstimates
