module
public import P.LocalExponentSumSubCorrection_M52190

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 MeasureTheory

theorem FiniteSetWithZeroAndFinset.measurable_set_ball_interval_1 (g : FiniteSetWithZeroAndFinset) (i : ℕ) : MeasurableSet (g.tendsto_centered_value_log i) := measurableSet_Ioc

theorem FiniteSetWithZeroAndFinset.exp_grid_succ (g : FiniteSetWithZeroAndFinset) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem FiniteSetWithZeroAndFinset.disjoint_of_index_ne (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ h_loc_12518 h_loc_6509
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h_loc_12518 h_loc_6509
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_condition.le
  linarith [h_loc_12518.2, h_loc_6509.1]

theorem ValuativeRankOneBounds.profile_transform_eq_on_cell {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    S.profile_transform μ = S.φ i₀ := by
  unfold ValuativeRankOneBounds.profile_transform
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ eva_108
    have : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (g.disjoint_of_index_ne eva_108) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem ValuativeRankOneBounds.level_value_on_cell {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    S.submodule_level_value μ = S.f i₀ := by
  unfold ValuativeRankOneBounds.submodule_level_value
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ eva_108
    have : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.mp (g.disjoint_of_index_ne eva_108) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem ValuativeRankOneBounds.profile_transform_off_cells {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    S.profile_transform μ = 0 := by
  unfold ValuativeRankOneBounds.profile_transform
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem ValuativeRankOneBounds.step_stable_of_endpoint_eq {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (s μ : ℝ) :
    S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.tendsto_centered_value_log i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.profile_transform_eq_on_cell hi₀ hμ, S.level_value_on_cell hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ eva_108
      have : μ ∉ g.tendsto_centered_value_log i := fun h' => Set.disjoint_left.mp (g.disjoint_of_index_ne eva_108) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.profile_transform_off_cells h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem FiniteSetWithZeroAndFinset.exp_step_bounds_1 (g : FiniteSetWithZeroAndFinset) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.inv_sq_pos]; linarith [g.scale_eq_4])
  rw [abs_of_pos g.inv_sq_pos] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.scale_eq_4]⟩

theorem ValuativeRankOneBounds.truncated_weight_integrable_on {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.tendsto_centered_value_log i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.beta_condition (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem ValuativeRankOneBounds.cell_integral_upper_bound {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.tendsto_centered_value_log i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.inv_sq_pos
  obtain ⟨h_le_5400, -⟩ := g.exp_step_bounds_1
  have hint := S.truncated_weight_integrable_on s i
  have height_linear_forms_le := g.exp_grid_succ i
  set lo := g.β * Real.exp (i * g.η) with h_arg_14609
  have hlo : 0 < lo := mul_pos g.beta_condition (Real.exp_pos _)
  have h_loc_18428 : g.tendsto_centered_value_log i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← height_linear_forms_le]; rfl
  rw [h_loc_18428] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with h_loc_5267
  have h_le_170 : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.pointwise_le i
  have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg eq_zero_of_rat_mul_integral hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [h_loc_5267, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 eq_zero_of_rat_mul_integral
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [h_loc_5267, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_le_170) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have h_integrable_21 : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left h_le_5400 hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint h_integrable_21 measurableSet_Ioc exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem ValuativeRankOneBounds.cell_indicator_bound {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.tendsto_centered_value_log i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.inv_sq_pos
  rw [integral_indicator (g.measurable_set_ball_interval_1 i), Measure.restrict_restrict (g.measurable_set_ball_interval_1 i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.tendsto_centered_value_log i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.tendsto_centered_value_log i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.truncated_weight_integrable_on s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurable_set_ball_interval_1 i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.beta_condition (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.cell_integral_upper_bound hs i
  · have hempty : g.tendsto_centered_value_log i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ
      rw [g.exp_grid_succ i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.exp_step_bounds_1
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have abv_100 : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem ValuativeRankOneBounds.weighted_integral_lower_bound {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.local_exponent_sum_sub_correction hi s P := by
  have h_loc_24996 : (fun μ => S.profile_transform μ * min (S.submodule_level_value μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.tendsto_centered_value_log i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.step_stable_of_endpoint_eq s μ
  rw [h_loc_24996, integral_finset_sum _ (fun i _ =>
    ((S.truncated_weight_integrable_on s i).integrable_indicator (g.measurable_set_ball_interval_1 i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.cell_indicator_bound hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ValuativeRankOneBounds.local_exponent_sum_sub_correction, Finset.sum_filter]
  ring

end com_125
