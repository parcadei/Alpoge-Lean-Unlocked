module
public import P.PolynomialScaleBoundOfMeasure_M07717
public import P.FiniteBallScaleParameters_M17391
public import P.IndexedWeightNonneg_M08063
public import P.IntegralAntitoneBounds_M67410
public import P.ProjectorZero_M69846
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.AuxiliaryParametersSucc_M57924
public import P.ProfileSequenceBound_M29175
import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.ValuativeRankOneBounds com_125.FiniteExponentialSum_1

theorem FiniteSetWithZeroAndFinset.log_interval_index_unique (g : FiniteSetWithZeroAndFinset) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.tendsto_centered_value_log i → μ ∈ g.tendsto_centered_value_log j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem FiniteSetWithZeroAndFinset.beta_lt_of_mem_band (g : FiniteSetWithZeroAndFinset) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.inv_sq_pos.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp h0)
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem FiniteSetWithZeroAndFinset.le_exp_of_mem_earlier_band (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_condition.le
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace Tow_100
variable {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L)

theorem measure_profile_le_one (j d : ℕ) (μ : ℝ) : t.measure_profile j d μ ≤ 1 := by
  unfold Tow_100.measure_profile
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, h_loc_12518⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, h_loc_12518]
      · exact zero_le_one
    · intro b _ eva_108
      have hb : μ ∉ g.tendsto_centered_value_log b := fun h => eva_108 (g.log_interval_index_unique h h_loc_12518)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem threshold_bound_le_degree (i : ℕ) : t.linear_functional_bound_of_thresholds i ≤ t.n := by
  unfold Tow_100.linear_functional_bound_of_thresholds Tow_100.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem measure_profile_bounded (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : nonnegative_function_family_bound n (t.measure_profile j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.measure_profile_le_one j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold Tow_100.measure_profile
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.linear_functional_bound_of_thresholds i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold Tow_100.measure_profile
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.linear_functional_bound_of_thresholds i
    · have h2 : d < t.linear_functional_bound_of_thresholds i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [Tow_100.measure_profile, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.linear_functional_bound_of_thresholds i := by have := t.threshold_bound_le_degree i; omega
    simp [this]

end Tow_100

theorem measure_index_le {m : ℕ} (hm : 4 ≤ m) : finite_measure_bound_3 (measure_index_bound m) ≤ m := by
  unfold finite_measure_bound_3 measure_index_bound
  omega

theorem indexed_weight_eq_zero_of_ge_double {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (h_loc_18223 : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : indexed_weight m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact indexed_weight_eq_zero_of_small h_loc_18223 hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr h_loc_18223)
    have hw : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by exact_mod_cast measure_index_le hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have h_le_1907 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h_loc_10909 : (finite_measure_bound_3 (measure_index_bound m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := indexed_mass_bound_eq_zero hμ0 h_loc_10909
    have h1 := indexed_weight_le_mass_bound m k h_loc_18223 hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (indexed_weight_nonneg m k wd r μ i)

theorem normalized_indexed_weight_profile {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (h_loc_18223 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    nonnegative_function_family_bound (2 * m) fun i μ => (conjugate_projector_intertwining A a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal := by
  have h_mem_2487 : 0 < measure_threshold (measure_index_bound m) := AntitoneIntegralBounds.measure_threshold_pos (by unfold measure_index_bound; omega)
  apply family_bound_of_vanish (g := fun μ i => conjugate_projector_intertwining A a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))) (C := 1)
  · intro i
    exact measurable_projector_comp A a ((measurable_indexed_weight m k wd r i).div_const _)
  · intro i μ
    exact projector_weight_le_one A a _
  · intro μ i
    have h := indexed_weight_antitone m k wd r μ (Nat.le_succ i)
    have h' : indexed_weight m k wd r μ (i + 1) / measure_threshold (measure_index_bound m) ≤
        indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m) := div_le_div_of_nonneg_right h h_mem_2487.le
    unfold conjugate_projector_intertwining
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [indexed_weight_eq_zero_of_ge_double (by omega) h_loc_18223 hr hk hi, zero_div, projector_zero]

theorem measurable_projector_profile_bounded (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    nonnegative_function_family_bound 1 (profile_sequence fun μ => (conjugate_projector_intertwining A α (φ μ)).toNNReal) :=
  profile_sequence_bound (measurable_projector_comp A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using projector_weight_le_one A α (φ μ)⟩

section TranslatedFrame
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end TranslatedFrame

end com_125
