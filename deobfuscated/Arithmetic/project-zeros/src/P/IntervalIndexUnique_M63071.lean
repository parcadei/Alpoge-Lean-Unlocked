module
public import P.LeSuccIterateOfAbsLe_M19124
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m : ℕ}

private theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → False := by
    intro a b hab ha hb
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.beta_condition.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sum_eq_single_scale {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.tendsto_centered_value_log i')
    (hz : ∀ i, μ ∉ g.tendsto_centered_value_log i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (interval_index_unique_1 hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((interval_index_unique_1 hm hμ) ▸ hi)

private theorem filtration_entry_eq_ite {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.tendsto_centered_value_log i') :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold ball_row_profile
  rw [sum_eq_single_scale hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem ball_row_eq_zero {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.tendsto_centered_value_log i) :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 0 := by
  unfold ball_row_profile
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem ball_row_profile_zero_or_one (k row j : ℕ) (μ : ℝ) :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 0 ∨ ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.tendsto_centered_value_log i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [filtration_entry_eq_ite hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (ball_row_eq_zero hμ)

private theorem ball_row_profile_le_one (k row j : ℕ) (μ : ℝ) : ball_row_profile g i₀ kl linear_approximation_filter k row j μ ≤ 1 := by
  rcases ball_row_profile_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem ball_row_profile_mono {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ ≤ ball_row_profile g i₀ kl linear_approximation_filter k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.tendsto_centered_value_log i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [filtration_entry_eq_ite hi', filtration_entry_eq_ite hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [ball_row_eq_zero hμ]
    exact zero_le

private theorem ball_row_profile_congr {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (hμ' : μ' ∈ g.tendsto_centered_value_log i) :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ = ball_row_profile g i₀ kl linear_approximation_filter k row j μ' := by
  rw [filtration_entry_eq_ite hμ, filtration_entry_eq_ite hμ']

private theorem measurable_ball_row_profile (k row j : ℕ) : Measurable (ball_row_profile g i₀ kl linear_approximation_filter k row j) := by
  unfold ball_row_profile
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem modular_error_lt_one (m k : ℕ) : modular_error m k < 1 := by
  unfold modular_error
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem modular_error_add_complement (m k : ℕ) : modular_error m k + (1 - modular_error m k) = 1 :=
  add_tsub_cancel_of_le (modular_error_lt_one m k).le

private theorem modular_error_antitone {m k k' : ℕ} (hk : k ≤ k') : modular_error m k' ≤ modular_error m k := by
  unfold modular_error
  gcongr

private theorem iterate_ball_bound_formula (d row j : ℕ) (μ : ℝ) : iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 then
      modular_error m (m - (d + 1)) + (1 - modular_error m (m - (d + 1))) * ball_row_profile g i₀ kl linear_approximation_filter (m - (d + 1)) row j μ
    else iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ := rfl

private theorem row_bound_le_ball_profile (d row j : ℕ) (μ : ℝ) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ ball_row_profile g i₀ kl linear_approximation_filter m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [iterate_ball_bound_formula]
    split_ifs with h
    · calc _ ≤ modular_error m (m - (d + 1)) + (1 - modular_error m (m - (d + 1))) * 1 := by
            gcongr; exact ball_row_profile_le_one _ _ _ _
        _ = 1 := by rw [mul_one]; exact modular_error_add_complement _ _
        _ = iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem iterate_ball_bound_le_one_1 (d row j : ℕ) (μ : ℝ) : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ 1 :=
  (row_bound_le_ball_profile d row j μ).trans (ball_row_profile_le_one _ _ _ _)

private theorem iterate_ball_bound_le_error (d row j : ℕ) (μ : ℝ) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 ∨ iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ modular_error m (m - d) := by
  induction d with
  | zero =>
    show ball_row_profile g i₀ kl linear_approximation_filter m row j μ = 1 ∨ ball_row_profile g i₀ kl linear_approximation_filter m row j μ ≤ modular_error m (m - 0)
    rcases ball_row_profile_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [iterate_ball_bound_formula]
    split_ifs with h
    · rcases ball_row_profile_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact modular_error_add_complement _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (modular_error_antitone (by omega)))

private theorem iterate_ball_bound_eq_one (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : ball_row_profile g i₀ kl linear_approximation_filter k' row j μ = 1) : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 := by
  induction d with
  | zero =>
    show ball_row_profile g i₀ kl linear_approximation_filter m row j μ = 1
    exact le_antisymm (ball_row_profile_le_one _ _ _ _) (h ▸ ball_row_profile_mono (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [iterate_ball_bound_formula]
    split_ifs with hc
    · have hs : ball_row_profile g i₀ kl linear_approximation_filter (m - (d + 1)) row j μ = 1 :=
        le_antisymm (ball_row_profile_le_one _ _ _ _) (h ▸ ball_row_profile_mono hk' le_rfl μ)
      rw [hs, mul_one]; exact modular_error_add_complement _ _
    · exact ht

private theorem iterate_ball_bound_succ_le (d row j : ℕ) (μ : ℝ) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ ≤ iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ := by
  induction d with
  | zero => exact ball_row_profile_mono le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [iterate_ball_bound_formula, iterate_ball_bound_formula]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1
      · by_cases h2 : iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact ball_row_profile_mono le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases iterate_ball_bound_le_error d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((modular_error_antitone (by omega)).trans le_self_add)
      · have h2 : ¬ iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (iterate_ball_bound_le_one_1 _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurable_iterate_ball_bound (d row j : ℕ) : Measurable (iterate_ball_bound g i₀ kl linear_approximation_filter m d row j) := by
  induction d with
  | zero => exact measurable_ball_row_profile _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 then
          modular_error m (m - (d + 1)) + (1 - modular_error m (m - (d + 1))) * ball_row_profile g i₀ kl linear_approximation_filter (m - (d + 1)) row j μ
        else iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ := funext fun μ => iterate_ball_bound_formula d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (measurable_ball_row_profile _ _ _))) ih

private theorem iterate_ball_bound_congr (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i)
    (hμ' : μ' ∈ g.tendsto_centered_value_log i) : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ' := by
  induction d with
  | zero => exact ball_row_profile_congr hμ hμ'
  | succ d ih => rw [iterate_ball_bound_formula, iterate_ball_bound_formula, ih, ball_row_profile_congr hμ hμ']

private theorem row_profile_eq_indicator {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)) (hh : i₀ ≤ i') :
    ball_row_profile g i₀ kl linear_approximation_filter k row j μ = if row + j < k then 1 else 0 := by
  rw [filtration_entry_eq_ite hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem iterate_ball_bound_eq_ite {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then modular_error m (row + j) else 1 := by
  induction d with
  | zero =>
    show ball_row_profile g i₀ kl linear_approximation_filter m row j μ = _
    rw [row_profile_eq_indicator hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [iterate_ball_bound_formula, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : modular_error m (row + j) ≠ 1 := (modular_error_lt_one _ _).ne
        have h_loc_21736 : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, h_loc_21736, if_false, if_true, hl, and_false]
      · have h_loc_21736 : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [row_profile_eq_indicator hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, modular_error_add_complement, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem ball_row_profile_dichotomy (hK : i₀ + linear_approximation_filter ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    com_125.nonnegative_function_family_bound n (ball_row_profile g i₀ kl linear_approximation_filter k row) ∧ g.is_ball_bound (ball_row_profile g i₀ kl linear_approximation_filter k row) ∧
      ∀ j μ, ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 0 ∨ ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 1 := by
  refine ⟨⟨fun j => measurable_ball_row_profile k row j, ⟨1, fun j μ => ball_row_profile_le_one k row j μ⟩,
    fun j μ => ball_row_profile_mono le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => ball_row_profile_congr hμ hμ', fun j μ hμ => ?_⟩, fun j μ => ball_row_profile_zero_or_one k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.tendsto_centered_value_log i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [filtration_entry_eq_ite hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact ball_row_eq_zero hμ
  · unfold ball_row_profile
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_loc_21171 : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i h_loc_21171]

theorem row_error_le_profile (hK : i₀ + linear_approximation_filter ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    com_125.nonnegative_function_family_bound n (iterate_ball_bound g i₀ kl linear_approximation_filter m d row) ∧ g.is_ball_bound (iterate_ball_bound g i₀ kl linear_approximation_filter m d row) ∧
      ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ ball_row_profile g i₀ kl linear_approximation_filter m row j μ := by
  have hs := ball_row_profile_dichotomy (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurable_iterate_ball_bound d row j, ⟨1, fun j μ => iterate_ball_bound_le_one_1 d row j μ⟩,
    fun j μ => iterate_ball_bound_succ_le d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => iterate_ball_bound_congr d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => row_bound_le_ball_profile d row j μ⟩
  · exact le_antisymm ((row_bound_le_ball_profile d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((row_bound_le_ball_profile d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem iterate_ball_row_bounds {k d row : ℕ} (entry_bound_and_exists_pullback : k + (d + 1) = m) (height_bihomogeneous_le : row ≤ k) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m d row = row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row + (1 - modular_error m k) • row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row ∧
    iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) row =
      row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row + (1 - modular_error m k) • ball_row_profile g i₀ kl linear_approximation_filter k row ∧
    (∀ j μ, ball_row_profile g i₀ kl linear_approximation_filter k row j μ ≤ row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row j μ) ∧
    (∀ j μ, row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row j μ ≤ modular_error m k) ∧
    (∀ j μ, row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row j μ ≠ 0 → row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row j μ = modular_error m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, ball_row_profile g i₀ kl linear_approximation_filter k row j μ = 1 → iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 :=
    fun j μ h => iterate_ball_bound_eq_one d row j μ (by omega) h
  have blo_104 : ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≠ 1 → iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ modular_error m k :=
    fun j μ h => ((iterate_ball_bound_le_error d row j μ).resolve_left h).trans (modular_error_antitone (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, row_weight, row_profile]
    by_cases ht : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, modular_error_add_complement]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [iterate_ball_bound_formula, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, row_weight]
    by_cases ht : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1
    · rw [if_pos ⟨height_bihomogeneous_le, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases ball_row_profile_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold row_profile
    rcases ball_row_profile_zero_or_one (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold row_weight
    split_ifs with ht
    exacts [le_rfl, blo_104 j μ ht]
  · unfold row_profile at h
    unfold row_weight
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem iterate_ball_bound_eq {k d row : ℕ} (entry_bound_and_exists_pullback : k + (d + 1) = m) (height_bihomogeneous_le : k < row) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) row = iterate_ball_bound g i₀ kl linear_approximation_filter m d row := by
  funext j μ
  rw [iterate_ball_bound_formula, if_neg (fun h => absurd h.1 (by omega))]

theorem iterate_le_finite_ball {κ : ℕ} (α : NormalizedWeightCoordinates κ m) (j : ℕ) (μ : ℝ) :
    iterate_ball_bound g i₀ kl linear_approximation_filter m m α.2 j μ ≤ finite_ball_weight_3 g i₀ kl linear_approximation_filter α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.tendsto_centered_value_log i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold finite_ball_weight_3
    rw [sum_eq_single_scale hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, iterate_ball_bound_eq_ite hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold modular_error
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (row_bound_le_ball_profile _ _ _ _).trans ?_
        rw [filtration_entry_eq_ite hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (row_bound_le_ball_profile _ _ _ _).trans (le_of_eq ?_)
      rw [filtration_entry_eq_ite hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (row_bound_le_ball_profile _ _ _ _).trans (le_of_eq (ball_row_eq_zero hμ)) |>.trans (zero_le)

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
