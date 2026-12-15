module
public import P.SiegelScaleEstimate_M48164
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales

open com_125 ExtendedRiemannHypothesis_1.Full_1

private theorem ball_intervals_disjoint (g : FiniteSetWithZeroAndFinset) {i k : ℕ} (hik : i ≠ k) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log k) := by
  wlog h : i < k generalizing i k
  · exact (this hik.symm (lt_of_le_of_ne (not_lt.mp h) hik.symm)).symm
  rw [Set.disjoint_left]
  intro μ hi hk
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hk
  have hle : ((i : ℝ) + 1) * g.η ≤ (k : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.inv_sq_pos.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_condition.le
  linarith [hi.2, hk.1]

private theorem measurable_set_ball_interval (g : FiniteSetWithZeroAndFinset) (i : ℕ) : MeasurableSet (g.tendsto_centered_value_log i) := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc

private theorem row_weight_eq_ite (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r l j : ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    finite_ball_weight_2 g f r l j μ = if j < f i₀ then
      (((5 * r + (r - (l + j)) - (l + j + 1 - f i₀) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) else 0 := by
  unfold finite_ball_weight_2
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [Set.indicator_of_mem hμ]
  · intro i _ eva_108
    have : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (ball_intervals_disjoint g eva_108) h hμ
    split_ifs <;> simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

private theorem ball_weight_eq_zero_outside_support (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r l j : ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    finite_ball_weight_2 g f r l j μ = 0 := by
  unfold finite_ball_weight_2
  refine Finset.sum_eq_zero fun i hi => ?_
  have := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [this]

private theorem ball_profile_of_mem (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) (r l j : ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    finite_ball_weight_1 g U r l j μ = if i₀ ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0 := by
  unfold finite_ball_weight_1
  by_cases hU : i₀ ∈ U
  · rw [if_pos hU, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ eva_108
      have : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (ball_intervals_disjoint g eva_108) h hμ
      simp [this]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hU, hi₀⟩) h
  · rw [if_neg hU]
    refine Finset.sum_eq_zero fun i hi => ?_
    have eva_108 : i ≠ i₀ := fun h => hU (h ▸ (Finset.mem_filter.mp hi).1)
    have : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (ball_intervals_disjoint g eva_108) h hμ
    simp [this]

private theorem ball_profile_eq_zero_of_not_mem (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) (r l j : ℕ) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) : finite_ball_weight_1 g U r l j μ = 0 := by
  unfold finite_ball_weight_1
  refine Finset.sum_eq_zero fun i hi => ?_
  have := h i (Finset.mem_filter.mp hi).2
  simp [this]

private theorem finite_ball_weight_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r l j : ℕ) (μ : ℝ) : finite_ball_weight_2 g f r l j μ ≤ 1 := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [row_weight_eq_ite g f r l j hi₀ hμ]
    split_ifs
    · refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (by omega : 5 * r + (r - (l + j)) - (l + j + 1 - f i₀) ≤ 10 * r)
    · positivity
  · push_neg at hμ
    rw [ball_weight_eq_zero_outside_support g f r l j hμ]; positivity

private theorem finite_ball_weight_antitone_step (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r l m : ℕ) (μ : ℝ) :
    finite_ball_weight_2 g f r l (m + 1) μ ≤ finite_ball_weight_2 g f r l m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [row_weight_eq_ite g f r l _ hi₀ hμ, row_weight_eq_ite g f r l _ hi₀ hμ]
    generalize f i₀ = F
    by_cases h1 : m + 1 < F
    · rw [if_pos h1, if_pos (by omega)]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : 5 * r + (r - (l + (m + 1))) - (l + (m + 1) + 1 - F) ≤
        5 * r + (r - (l + m)) - (l + m + 1 - F))
    · rw [if_neg h1]
      positivity
  · push_neg at hμ
    rw [ball_weight_eq_zero_outside_support g f r l _ hμ, ball_weight_eq_zero_outside_support g f r l _ hμ]

theorem nonnegative_family_bound_mono {m N : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : nonnegative_function_family_bound m a) (hmN : m ≤ N) : nonnegative_function_family_bound N a :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hmN hk)⟩

theorem nonnegative_family_bound_sub {N : ℕ} {a : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (h : nonnegative_function_family_bound N a) :
    nonnegative_function_family_bound N fun m μ => a m μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h
  refine ⟨fun m => (hm m).sub_const θ, ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun k hk => ?_⟩
  funext μ
  simp [congrFun (hz k hk) μ]

theorem ball_bound_sub_const {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (h : g.is_ball_bound a) :
    g.is_ball_bound fun m μ => a m μ - θ := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [h.1 m i hi μ hμ μ' hμ']
  · simp [h.2 m μ hμ]

theorem finite_ball_weight_bound_3 (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) (n' r l : ℕ) :
    nonnegative_function_family_bound n' (finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => finite_ball_weight_le_one g _ r l m μ⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have key : ∀ i, Measurable fun μ : ℝ => (if m < (if i ∈ U then n' else 0) then
        (((5 * r + (r - (l + m)) - (l + m + 1 - (if i ∈ U then n' else 0)) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) •
          (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ else 0) := by
      intro i
      by_cases hm : m < (if i ∈ U then n' else 0)
      · simp only [hm, ↓reduceIte]
        exact ((measurable_one : Measurable (1 : ℝ → ℝ≥0)).indicator (measurable_set_ball_interval g i)).const_smul
          ((((5 * r + (r - (l + m)) - (l + m + 1 - (if i ∈ U then n' else 0)) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)))
      · simp only [hm, ↓reduceIte]
        exact measurable_const
    exact Finset.measurable_sum _ fun i _ => key i
  · exact finite_ball_weight_antitone_step g _ r l m μ
  · funext μ
    simp only [finite_ball_weight_2, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    split_ifs <;> omega

theorem finite_ball_weight_bound_1 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (r l : ℕ) : g.is_ball_bound (finite_ball_weight_2 g f r l) :=
  ⟨fun m i hi μ hμ μ' hμ' => by rw [row_weight_eq_ite g f r l m hi hμ, row_weight_eq_ite g f r l m hi hμ'],
    fun m μ h => ball_weight_eq_zero_outside_support g f r l m h⟩

theorem finite_ball_weight_le_one_1 (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : ℕ) : ∀ j μ, finite_ball_weight_2 g f r l j μ ≤ 1 :=
  fun j μ => finite_ball_weight_le_one g f r l j μ

theorem indicator_ball_weight_sub_half (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) {n' r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n') (l : ℕ) :
    (fun j μ => finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) =
      (1 / 10 : ℝ≥0) • finite_ball_weight_1 g U r l := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [row_weight_eq_ite g _ r l j hi₀ hμ, ball_profile_of_mem g U r l j hi₀ hμ]
    by_cases hi : i₀ ∈ U
    · simp only [hi, if_true]
      by_cases hj : j < n'
      · rw [if_pos hj]
        by_cases hν : l + j + 1 ≤ n'
        · have h0 : l + j + 1 - n' = 0 := by omega
          rw [h0, Nat.sub_zero]
          generalize r - (l + j) = x
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have key : ((5 * r + x : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) = 1 / 2 + 1 / 10 * ((x : ℝ≥0) / (r : ℝ≥0)) := by
            apply NNReal.eq
            push_cast
            field_simp
            ring
          rw [key, add_tsub_cancel_left]
        · have hx : r - (l + j) = 0 := by omega
          have hN : 5 * r + (r - (l + j)) - (l + j + 1 - n') ≤ 5 * r := by omega
          rw [hx]
          simp only [Nat.cast_zero, zero_div, mul_zero]
          apply tsub_eq_zero_of_le
          rw [hx] at hN
          generalize 5 * r + 0 - (l + j + 1 - n') = N at hN ⊢
          rw [← NNReal.coe_le_coe]
          have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          have hN' : (N : ℝ) ≤ 5 * r := by exact_mod_cast hN
          push_cast
          rw [div_le_iff₀ (by positivity)]
          linarith
      · rw [if_neg hj]
        have hx : r - (l + j) = 0 := by omega
        simp [hx]
    · simp [hi]
  · push_neg at hμ
    rw [ball_weight_eq_zero_outside_support g _ r l j hμ, ball_profile_eq_zero_of_not_mem g U r l j hμ]
    simp

theorem indicator_ball_weight_bound (g : FiniteSetWithZeroAndFinset) (U : Finset ℕ) (n' r l i₀ : ℕ) (ϖ : ℝ≥0)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    (hU : ∀ i ∈ U, i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    ∀ j μ, finite_ball_weight_2 g (fun i => if i ∈ U then n' else 0) r l j μ ≠ 0 →
      ∃ i ∈ Finset.Ico i₀ (i₀ + ⌈Real.log (8 / 5) / g.η⌉₊), μ ∈ g.tendsto_centered_value_log i := by
  intro j μ eva_108
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, h_loc_12518⟩ := hμ
    rw [row_weight_eq_ite g _ r l j hi h_loc_12518] at eva_108
    have hiU : i ∈ U := by
      by_contra hiU
      apply eva_108
      simp [hiU]
    have hsub := (hU i hiU).2
    have hη := g.inv_sq_pos
    have hβ := g.beta_condition
    have hlo : g.β * Real.exp ((i : ℝ) * g.η) < g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (lt_add_one _) hη)) hβ
    have hu := hsub (show g.β * Real.exp (((i : ℝ) + 1) * g.η) ∈ g.tendsto_centered_value_log i from Set.right_mem_Ioc.mpr hlo)
    rw [Set.mem_Icc, hϖ] at hu
    have hb : 0 < g.β * Real.exp ((i₀ : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
    refine ⟨i, Finset.mem_Ico.mpr ⟨?_, ?_⟩, h_loc_12518⟩
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1) ≤ i₀ := by exact_mod_cast hlt
      have h2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i₀ : ℝ) * g.η) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hη.le)
      have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
      linarith [hu.1]
    · have h1 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * (8 / 5 * Real.exp ((i₀ : ℝ) * g.η)) := by
        linarith [hu.2]
      have h2 := le_of_mul_le_mul_left h1 hβ
      have h3 : 8 / 5 * Real.exp ((i₀ : ℝ) * g.η) = Real.exp (Real.log (8 / 5) + (i₀ : ℝ) * g.η) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h3, Real.exp_le_exp] at h2
      have h4 : (i : ℝ) + 1 - i₀ ≤ Real.log (8 / 5) / g.η := by
        rw [le_div_iff₀ hη]
        linarith
      have h5 := (h4.trans (Nat.le_ceil _))
      have abv_100 : ((i + 1 : ℕ) : ℝ) ≤ ((i₀ + ⌈Real.log (8 / 5) / g.η⌉₊ : ℕ) : ℝ) := by
        push_cast
        linarith
      have h7 := Nat.cast_le.mp abv_100
      omega
  · push_neg at hμ
    exact absurd (ball_weight_eq_zero_outside_support g _ r l j hμ) eva_108

theorem exp_ceil_log_le (g : FiniteSetWithZeroAndFinset) {T : ℝ} (hT : 100 ≤ T) :
    Real.exp (⌈Real.log (8 / 5) / g.η⌉₊ * g.η) ≤ 2 * (1 - 1 / T) := by
  have hη := g.inv_sq_pos
  have complex_coordinates := g.scale_eq_4
  have hx0 : 0 ≤ Real.log (8 / 5) / g.η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hc := Nat.ceil_lt_add_one hx0
  have hx : Real.log (8 / 5) / g.η * g.η = Real.log (8 / 5) := div_mul_cancel₀ _ hη.ne'
  have h1 : (⌈Real.log (8 / 5) / g.η⌉₊ : ℝ) * g.η ≤ Real.log (8 / 5) + g.η := by
    have := mul_le_mul_of_nonneg_right hc.le hη.le
    linarith
  have h2 : Real.exp g.η ≤ 1 + 2 * g.η := by
    have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith)
    rw [abs_of_pos hη] at h
    linarith [le_abs_self (Real.exp g.η - 1)]
  have hT' : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  calc Real.exp (⌈Real.log (8 / 5) / g.η⌉₊ * g.η) ≤ Real.exp (Real.log (8 / 5) + g.η) :=
        Real.exp_le_exp.mpr h1
    _ = 8 / 5 * Real.exp g.η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 * (1 - 1 / T) := by linarith

theorem log_ceiling_estimate (g : FiniteSetWithZeroAndFinset) {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) :
    i₀ + ⌈Real.log (8 / 5) / g.η⌉₊ ≤ g.K := by
  have h : ⌈Real.log (8 / 5) / g.η⌉₊ ≤ ⌈Real.log 2 / g.η⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) g.inv_sq_pos.le)
  omega

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales
