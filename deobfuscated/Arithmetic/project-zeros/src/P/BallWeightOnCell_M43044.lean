module

public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.ExistsUniformWeightPowerBound_M38826


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.MeasurableBaseSets.ExponentialWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem ball_interval_index_unique {g : FiniteSetWithZeroAndFinset} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') : i = i' := by
  simp only [com_125.FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h h'
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.inv_sq_pos.le)) g.beta_condition.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.inv_sq_pos.le)) g.beta_condition.le
    linarith [h.1, h'.2]

theorem ball_weight_on_cell {g : FiniteSetWithZeroAndFinset} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (j : ℕ) :
    Full_1.ball_weight_sequence g f j μ = if j < f i then 1 else 0 := by
  simp only [Full_1.ball_weight_sequence]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.tendsto_centered_value_log b := fun hb' => hb (ball_interval_index_unique hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem ball_weight_off_cells {g : FiniteSetWithZeroAndFinset} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (j : ℕ) :
    Full_1.ball_weight_sequence g f j μ = 0 := by
  simp only [Full_1.ball_weight_sequence]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem finite_ball_weight_sequence_bound {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ linear_approximation_filter : ℕ)
    (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) :
    com_125.nonnegative_function_family_bound n (Full_1.ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) ∧
      (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).is_ball_bound (Full_1.ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) ∧
      (∀ j μ, (Full_1.ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (Full_1.ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) j μ ≠ 0 → (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (Full_1.ball_weight_sequence (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).K, μ ∈ (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      rw [ball_weight_on_cell _ hi h_loc_12518]
      split_ifs <;> simp
    · push_neg at hμ
      rw [ball_weight_off_cells _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => ball_weight_off_cells _ hμ j⟩, hle, fun j μ eva_108 => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [com_125.FiniteSetWithZeroAndFinset.tendsto_centered_value_log]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).K, μ ∈ (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      rw [ball_weight_on_cell _ hi h_loc_12518, ball_weight_on_cell _ hi h_loc_12518]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [ball_weight_off_cells _ hμ, ball_weight_off_cells _ hμ]
  · funext μ
    simp only [Full_1.ball_weight_sequence, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ FiniteMeasure_2.approximation_indices η i₀ linear_approximation_filter then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [ball_weight_on_cell _ hi hμ, ball_weight_on_cell _ hi hμ']
  · by_cases hμ : ∃ i < (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).K, μ ∈ (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      simp only [com_125.FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h_loc_12518
      have hβ := (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).beta_condition
      have hlt_103 : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp hlt_103)) h_loc_12518.1
      · have h_loc_21171 : ((i : ℝ) + 1) ≤ ((i₀ + linear_approximation_filter : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp  ((i + 1) * η) ≤
            (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp (((i₀  + linear_approximation_filter : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_loc_21171 hη.le)) hβ.le
        have h2 : (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp  (((i₀ + linear_approximation_filter : ℕ) : ℝ) * η) = h * Real.exp (linear_approximation_filter * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + linear_approximation_filter : ℕ) : ℝ) * η) = h * Real.exp (linear_approximation_filter * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have h_loc_19720 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := by
          rw [h_loc_10353]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have h_loc_22944 : (linear_approximation_filter : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right h_loc_19720 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have h_le_1778 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have h_le_2791 : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (linear_approximation_filter : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (linear_approximation_filter * η) < 3 := by
          calc Real.exp (linear_approximation_filter * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (linear_approximation_filter * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp ((i + 1) * η) := h_loc_12518.2
        linarith
    · push_neg at hμ
      exact absurd (ball_weight_off_cells _ hμ j) eva_108

end ExtendedRiemannHypothesis_1.Base.MeasurableBaseSets.ExponentialWeights
