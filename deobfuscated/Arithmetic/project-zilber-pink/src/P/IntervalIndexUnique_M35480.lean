module
public import P.ConcatenateIntervalsBound_M60849
public import P.IntegralTailHypotheses_M06867
public import P.MonotoneWindowEstimate_M45609
public import P.DisjointOfIndexNe_M04793

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125
open Ari_102 MeasureTheory

private theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    i = j := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.beta_condition.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.inv_sq_pos.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem beta_lt_of_mem_interval {g : FiniteSetWithZeroAndFinset} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) : g.β < μ := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.beta_condition.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le))
    _ < μ := hμ.1

private theorem ball_subset_exponential_interval {g : FiniteSetWithZeroAndFinset} {i : ℕ} (hi : i < g.K) :
    g.tendsto_centered_value_log i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨beta_lt_of_mem_interval hμ, ?_⟩
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ
  have h_loc_21171 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_loc_21171 g.inv_sq_pos.le)) g.beta_condition.le)

private theorem exists_integer_filtration (g : FiniteSetWithZeroAndFinset) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.tendsto_centered_value_log i := by
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have h_loc_13972 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [h_loc_13972] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [h_loc_13972] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc, hcast]
  rw [h_loc_13972]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem exp_mul_mem_shifted_log_interval {g : FiniteSetWithZeroAndFinset} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    Real.exp (L * g.η) * μ ∈ g.tendsto_centered_value_log (i + L) := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem sum_indicators_on_cell (g : FiniteSetWithZeroAndFinset) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    ∑ j ∈ Finset.range g.K, c j * (g.tendsto_centered_value_log j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.tendsto_centered_value_log j := fun h => hj (interval_index_unique_1 h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem sum_indicators_eq_zero (g : FiniteSetWithZeroAndFinset) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ∑ j ∈ Finset.range g.K, c j * (g.tendsto_centered_value_log j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem ValuativeRankOneBounds.submodule_level_value_on_cell {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i) : S.submodule_level_value μ = S.f i := by
  unfold ValuativeRankOneBounds.submodule_level_value
  exact sum_indicators_on_cell g (fun j => (S.f j : ℝ)) hi hμ

private theorem ValuativeRankOneBounds.level_value_zero {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    S.submodule_level_value μ = 0 := by
  unfold ValuativeRankOneBounds.submodule_level_value
  exact sum_indicators_eq_zero g (fun j => (S.f j : ℝ)) hμ

private theorem ValuativeRankOneBounds.profile_transform_eq_zero {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    S.profile_transform μ = 0 := by
  unfold ValuativeRankOneBounds.profile_transform
  exact sum_indicators_eq_zero g (fun j => (S.φ j : ℝ)) hμ

private theorem ValuativeRankOneBounds.submodule_level_value_nonneg {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (μ : ℝ) : 0 ≤ S.submodule_level_value μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem ValuativeRankOneBounds.profile_transform_mem_unit_interval {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (μ : ℝ) : 0 ≤ S.profile_transform μ ∧ S.profile_transform μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.profile_transform_eq_on_cell hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.pointwise_le i⟩
  · push Not at h
    rw [S.profile_transform_eq_zero h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem ValuativeRankOneBounds.measurable_submodule_level_value {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) : Measurable S.submodule_level_value := by
  unfold ValuativeRankOneBounds.submodule_level_value
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem ValuativeRankOneBounds.measurable_profile_transform {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) : Measurable S.profile_transform := by
  unfold ValuativeRankOneBounds.profile_transform
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem ValuativeRankOneBounds.profile_transform_mul_min {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.profile_transform μ * min (S.submodule_level_value μ * μ) s = min (S.submodule_level_value μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.profile_transform_eq_on_cell hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.profile_transform_eq_zero h, S.level_value_zero h]
    simp [min_eq_left hs]

private theorem ValuativeRankOneBounds.integrable_on_truncated_profile {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) :=
    (S.measurable_profile_transform.mul ((S.measurable_submodule_level_value.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i := fun i hi h => hμ (ball_subset_exponential_interval hi h)
      rw [S.profile_transform_eq_zero this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.beta_condition.trans hμ.1
    obtain ⟨h0, h1⟩ := S.profile_transform_mem_unit_interval μ
    have hm0 : 0 ≤ min (S.submodule_level_value μ * μ) s := le_min (mul_nonneg (S.submodule_level_value_nonneg μ) hμ0.le) hs
    have hm1 : min (S.submodule_level_value μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.beta_condition hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem ValuativeRankOneBounds.truncated_profile_nonneg {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.profile_transform_mem_unit_interval μ).1 (le_min (mul_nonneg (S.submodule_level_value_nonneg μ) hμ.le) hs)) hμ.le

private theorem Tow_100.measure_scale_on_interval {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log j) :
    t.real_scale_1 μ = t.exists_common_period_mod_ideal j := by
  unfold Tow_100.real_scale_1
  split_ifs with hle
  · exact absurd hle (not_le.mpr (beta_lt_of_mem_interval hμ))
  by_cases hj : j < g.K
  · exact sum_indicators_on_cell g (fun i => (t.exists_common_period_mod_ideal i : ℝ)) hj hμ
  · rw [sum_indicators_eq_zero g _ (fun i hi h => hj (by rwa [interval_index_unique_1 h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem tower_cutoff_of_indicator_steps {g : FiniteSetWithZeroAndFinset} {L : ℕ} (exists_common_period_mod_ideal : Tow_100 g L) {iA is_term_binary_apply : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K) (h1 : ∀ i, iA ≤ i → i < is_term_binary_apply → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 1) (h0 : ∀ i, is_term_binary_apply ≤ i → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : IntegralTailHypotheses r exists_common_period_mod_ideal.n F exists_common_period_mod_ideal.real_scale_1 m c M j₀ vr a top)
    (h_loc_306 : vr = Real.exp (L * g.η)) (degree_budget : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (is_term_binary_apply * g.η))
    {P : ℕ} (hP : 2 ≤ P) (h_le_6846 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ)
    (hs : s = depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr μ / μ) -
        4 * exists_common_period_mod_ideal.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.rank_one_bounds_of_indices iA is_term_binary_apply).local_exponent_sum_sub_correction (r * a) s P + (exists_common_period_mod_ideal.rank_one_bounds_1 iA).local_exponent_sum_sub_correction (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_lt_1015 : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (depth_nonneg_and_le hD (div_pos h_lt_1015 hP0)).1
    · rw [hs]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have h_le_4646 : ∀ i < g.K, ∀ μ ∈ g.tendsto_centered_value_log i,
      (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ = if i < iA then (exists_common_period_mod_ideal.linear_functional_bound_of_thresholds i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [ValuativeRankOneBounds.submodule_level_value_on_cell _ hi hμ]
    by_cases h' : i < iA <;> simp [Tow_100.rank_one_bounds_1, h']
  have h_loc_21738 : ∀ i < g.K, ∀ μ ∈ g.tendsto_centered_value_log i,
      (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ = if iA ≤ i ∧ i < is_term_binary_apply then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [ValuativeRankOneBounds.submodule_level_value_on_cell _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < is_term_binary_apply <;> simp [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, h']
  have hn1 : iA < is_term_binary_apply → (1 : ℝ) ≤ exists_common_period_mod_ideal.n := by
    intro hlt
    have e2 : exists_common_period_mod_ideal.exists_common_period_mod_ideal iA ≤ exists_common_period_mod_ideal.exists_common_period_mod_ideal 0 := exists_common_period_mod_ideal.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (exists_common_period_mod_ideal.exists_common_period_mod_ideal 0 : ℝ)
    exact_mod_cast e2
  have adj_101 : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := h'
      rw [h_loc_21738 i hi μ h_loc_12518, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h_loc_12518
        exact h_loc_12518.1
      linarith [parabolic_lie_automorphism_exp_of_nilpotent_ad iA i hi1]
    · push Not at h'
      exact ValuativeRankOneBounds.level_value_zero _ h'
  have pol_110 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ = 1 ∧
      (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, norm_inv_two_mul_i_le_one, h_loc_12518⟩ := exists_integer_filtration g hlo (hhi.trans_eq hH)
    have h_loc_21171 : i < g.K := by omega
    rw [h_loc_21738 i h_loc_21171 μ h_loc_12518, h_le_4646 i h_loc_21171 μ h_loc_12518]
    simp [not_lt.mpr hi1, hi1, norm_inv_two_mul_i_le_one]
  have eq_zero_of_rat_mul_integral : ∀ μ, 0 ≤ (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ := fun μ =>
    add_nonneg (ValuativeRankOneBounds.submodule_level_value_nonneg _ μ) (ValuativeRankOneBounds.submodule_level_value_nonneg _ μ)
  have pairing_neg_left : ∀ μ, (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ ≤ exists_common_period_mod_ideal.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := h'
      rw [h_le_4646 i hi μ h_loc_12518, h_loc_21738 i hi μ h_loc_12518]
      have h_loc_16055 : (exists_common_period_mod_ideal.linear_functional_bound_of_thresholds i : ℝ) ≤ exists_common_period_mod_ideal.n := by
        show (exists_common_period_mod_ideal.linear_functional_bound_of_thresholds i : ℝ) ≤ (exists_common_period_mod_ideal.exists_common_period_mod_ideal 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (exists_common_period_mod_ideal.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact h_loc_16055
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [ValuativeRankOneBounds.level_value_zero _ h', ValuativeRankOneBounds.level_value_zero _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ :=
    (ValuativeRankOneBounds.measurable_submodule_level_value _).add (ValuativeRankOneBounds.measurable_submodule_level_value _)
  have h_lt_674 : ∀ μ < g.β, (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i := fun i _ h => absurd (beta_lt_of_mem_interval h) (not_lt.mpr hμ.le)
    rw [ValuativeRankOneBounds.level_value_zero _ h', ValuativeRankOneBounds.level_value_zero _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ = 1 := by
    intro μ hμ
    rw [(pol_110 μ hμ).1, (pol_110 μ hμ).2, zero_add]
  have h_ne_zero_609 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr μ ∧
      depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr μ ≤ μ * ((exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ) := by
    rintro μ ⟨hμ0, h_loc_5612⟩
    refine ⟨(depth_nonneg_and_le hD hμ0).1, (depth_le_scaled_difference hD ⟨hμ0, h_loc_5612⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : exists_common_period_mod_ideal.real_scale_1 μ = exists_common_period_mod_ideal.n := by
        unfold Tow_100.real_scale_1
        rw [if_pos hμβ]
        rfl
      have h_lt_1271 : exists_common_period_mod_ideal.real_scale_1 (vr * μ) = exists_common_period_mod_ideal.n := by
        by_cases wed_100 : vr * μ ≤ g.β
        · unfold Tow_100.real_scale_1; rw [if_pos wed_100]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [h_loc_306]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, h_loc_132, hj⟩ := exists_integer_filtration g (a := 0) (b := L) (by simpa using not_le.mp wed_100) hv'
          rw [Tow_100.measure_scale_on_interval exists_common_period_mod_ideal hj, exists_common_period_mod_ideal.flat j h_loc_132]
          rfl
      rw [hTμ, h_lt_1271, sub_self]
      exact eq_zero_of_rat_mul_integral μ
    · obtain ⟨i, -, hi, h_loc_12518⟩ := exists_integer_filtration g (a := 0) (b := is_term_binary_apply) (by simpa using not_le.mp hμβ)
        (h_loc_5612.trans_eq hH)
      have h_loc_21171 : i < g.K := by omega
      rw [Tow_100.measure_scale_on_interval exists_common_period_mod_ideal h_loc_12518, h_loc_306, Tow_100.measure_scale_on_interval exists_common_period_mod_ideal (exp_mul_mem_shifted_log_interval L h_loc_12518), h_le_4646 i h_loc_21171 μ h_loc_12518,
        h_loc_21738 i h_loc_21171 μ h_loc_12518]
      by_cases h_arg_4785 : i < iA
      · rw [if_pos h_arg_4785, if_neg (by omega), add_zero]; unfold Tow_100.linear_functional_bound_of_thresholds
        rw [Nat.cast_sub (exists_common_period_mod_ideal.anti (Nat.le_add_right i L))]
      · rw [if_neg h_arg_4785, if_pos ⟨not_lt.mp h_arg_4785, hi⟩, h1 i (not_lt.mp h_arg_4785) hi, h0 (i + L) (by omega)]
        norm_num
  have h_mem_2279 : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have finite_place_matrix_height : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad iA is_term_binary_apply h_loc_1265
  have scaled_corrections_mem_valuation_subring := monotone_window_estimate (f := fun μ => (exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ)
    (de := depth F exists_common_period_mod_ideal.real_scale_1 j₀ vr) (n := (exists_common_period_mod_ideal.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) eq_zero_of_rat_mul_integral pairing_neg_left hfm h_lt_674 hf1 (depth_monotone_on_positive hD) h_ne_zero_609 hβ h_mem_2279
    (by positivity) finite_place_matrix_height hP2 h_le_6846 theta_pos_1 hs
  beta_reduce at scaled_corrections_mem_valuation_subring
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ + (g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (exists_common_period_mod_ideal.rank_one_bounds_1 iA).profile_transform μ * min ((exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (exists_common_period_mod_ideal.rank_one_bounds_1 iA).profile_transform μ * min ((exists_common_period_mod_ideal.rank_one_bounds_1 iA).submodule_level_value μ * μ) s / μ)]
    · apply setIntegral_mono_set (ValuativeRankOneBounds.integrable_on_truncated_profile _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact ValuativeRankOneBounds.truncated_profile_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [adj_101 μ hμ.2, add_zero, ValuativeRankOneBounds.profile_transform_mul_min _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.rank_one_bounds_of_indices iA is_term_binary_apply).profile_transform μ * min ((g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.rank_one_bounds_of_indices iA is_term_binary_apply).profile_transform μ * min ((g.rank_one_bounds_of_indices iA is_term_binary_apply).submodule_level_value μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt h_le_6846 hμ.1
      apply setIntegral_mono_set (ValuativeRankOneBounds.integrable_on_truncated_profile _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact ValuativeRankOneBounds.truncated_profile_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [ValuativeRankOneBounds.profile_transform_mul_min _ (fun _ => rfl) hs0, (pol_110 μ hμ).1, one_mul]
  have extend_with_witnesses := (exists_common_period_mod_ideal.rank_one_bounds_1 iA).weighted_integral_lower_bound (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.rank_one_bounds_of_indices iA is_term_binary_apply).weighted_integral_lower_bound (hi := r * a) (P := P) hs0 (by omega) h_lt_1015.le
  linarith

end com_125
