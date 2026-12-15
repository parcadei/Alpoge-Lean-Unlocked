module
public import P.TowerWeightBound_M94077
public import P.NotMemIntervalOfUpperLt_M70438

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

open com_125.ValuativeRankOneBounds FiniteMeasureConstraints NonnegativeSum_1
open scoped NNReal

section
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}

theorem tower_error_profile_bound (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.ball_scale_bound L) :
    tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ =
      (tower_constants_at hT α a α.isLt).measure_profile (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hr := hT.mem_iff_sub_const_bounded α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_condition
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have h_mem_2487 := measure_threshold_pos_1 hm
  have hj : g.ball_scale_bound L = g.β * Real.exp (L * g.η) := rfl
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_4147 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.log_size_condition
  have h_le_6414 : r α * wd / (2 * k) ≤ g.ball_scale_bound L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_loc_18223.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [tower_error_outside_interval hR hT hE α a d (Or.inl hμβ),
      measure_profile_eq_zero_off _ (fun i _ => not_mem_ball_of_le_beta hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := exists_log_interval_of_le hμβ (by rw [← hj]; exact hμ)
  have hei_109 : (tower_constants_at hT α a α.isLt).measure_profile L d μ =
      if d < (tower_constants_at hT α a α.isLt).linear_functional_bound_of_thresholds i₀ then 1 else 0 := measure_profile_eq_indicator _ hmem hi₀
  rw [measure_profile_eq_indicator _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold tower_error_profile
  rw [hei_109, profile_sequence_apply]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := indexed_weight_eq_zero_of_small (m := m) h_loc_18223 hr0 hk hμs d
    have hφ : ball_weight_function g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans h_le_6414)
    rw [hW, hφ, zero_div, projector_weight_zero, projector_weight_zero, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 h_loc_18223)]
    linarith
  have htop : is_term_binary_apply α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (is_term_binary_apply α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ is_term_binary_apply α by omega)) g.inv_sq_pos.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.logarithmic_bound_2
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have h_ne_zero_457 : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have complex_derivative_eq := mul_le_mul_of_nonneg_left h5 h_ne_zero_457.le
    have matrix_differential_eq := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [threshold_bound_eq_finite_count hT α.isLt hi₀ htop]
  by_cases hd : d < finite_count_bound m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ finite_count_bound m (2 ^ h) k a := by unfold finite_count_bound hom_congruence_of_trace_nondegenerate; omega
    have has_matrix_derivative_at_ratio : d ≠ 0 := by omega
    have hM : indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d ≤ integral_error_bound (measure_index_bound m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := index_lt_cutoff_of_mass_gt (two_le_measure_index_bound hm) (integral_error_nonneg hm _ _)
        (div_pos hμ0 (mul_pos hr0 h_loc_18223)) hc
      have h2 : hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) a) (μ / (r α * wd)) ≤
          hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        trace_congruence_antitone _ _ hy
      unfold finite_count_bound at hd
      omega
    rw [if_neg has_matrix_derivative_at_ratio, add_zero,
      projector_eq_zero_of_le hA h_mem_2487 ((indexed_weight_le_mass_bound m k h_loc_18223 hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem tower_error_above_scale (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.ball_scale_bound L < μ) :
    ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a 0 μ : ℝ) -
        ((tower_constants_at hT α a α.isLt).measure_profile (iA α) 0 μ : ℝ)) ^ 2 ≤
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hr := hT.mem_iff_sub_const_bounded α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_condition
  have hti := hT.tiles α α.isLt
  have hj : g.ball_scale_bound L = g.β * Real.exp (L * g.η) := rfl
  have h_loc_16951 : g.β < g.ball_scale_bound L := by
    have hL : (0 : ℝ) < L := by have := hT.length_pos_1; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.inv_sq_pos
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have h_loc_6707 : (tower_constants_at hT α a α.isLt).measure_profile L 0 μ = 0 :=
    measure_profile_eq_zero_off _ (fun i hi => not_mem_interval_of_upper_lt hi (by rw [← hj]; exact hμ))
  have hlo := projector_mem_unit_interval (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ)
  have h_le_3519 := projector_mem_unit_interval (2 ^ h) a (indexed_weight m k wd (r α) μ 0 / measure_threshold (measure_index_bound m))
  have hs : (tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ 0 / measure_threshold (measure_index_bound m)) +
        conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ)) := by
    unfold tower_error_profile
    rw [profile_sequence_apply, if_pos rfl, h_loc_6707, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ h_le_3519.1]
  rw [hs]
  by_cases h_ne_zero_69 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_log_interval_of_le (h_loc_16951.trans hμ) h_ne_zero_69
    have h_loc_11844 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact not_mem_interval_of_upper_lt hc (by rw [← hj]; exact hμ) hmem
    have htop := binary_index_le_add hR hT α.isLt h_loc_11844
    have h_lt_145 : i₀ < is_term_binary_apply α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold hom_congruence_of_trace_nondegenerate
      omega
    rw [measure_profile_eq_indicator _ hmem hi₀, measure_error_cutoff_bound hT α.isLt h_loc_11844 h_lt_145 htop, if_pos hpos,
      if_pos h_ne_zero_69, NNReal.coe_one]
    have e1 : conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ) ≤
        min 1 (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ 0 / measure_threshold (measure_index_bound m)) +
          conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [h_le_3519.1])
    have e2 := min_le_left (1 : ℝ) (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ 0 / measure_threshold (measure_index_bound m)) +
          conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ))
    nlinarith
  · push Not at h_ne_zero_69
    rw [measure_profile_eq_zero_off _ (fun i hi => not_mem_interval_of_upper_lt hi h_ne_zero_69), if_neg (not_le.mpr h_ne_zero_69),
      indexed_weight_eq_zero_above hT α.isLt h_ne_zero_69 0, zero_div, projector_weight_zero, zero_add, min_eq_right hlo.2]
    simp

theorem tower_error_above_cutoff (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.ball_scale_bound L < μ) :
    ((tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ : ℝ) -
        ((tower_constants_at hT α a α.isLt).measure_profile (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < scale_cutoff_2 (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < scale_cutoff_2 (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.tendsto_centered_value_log i).indicator 1 μ *
          ((if d < scale_cutoff_2 (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < scale_cutoff_2 (measure_index_bound m) (integral_error_bound (measure_index_bound m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hr := hT.mem_iff_sub_const_bounded α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_condition
  have hti := hT.tiles α α.isLt
  have hj : g.ball_scale_bound L = g.β * Real.exp (L * g.η) := rfl
  have h_loc_16951 : g.β < g.ball_scale_bound L := by
    have hL : (0 : ℝ) < L := by have := hT.length_pos_1; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.inv_sq_pos
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have h_mem_2487 := measure_threshold_pos_1 hm
  have hB := two_le_measure_index_bound hm
  have has_matrix_derivative_at_ratio : d ≠ 0 := by omega
  have hj0 : 0 < g.ball_scale_bound L := hβ.trans h_loc_16951
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 h_loc_18223
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have h_loc_6707 : (tower_constants_at hT α a α.isLt).measure_profile L d μ = 0 :=
    measure_profile_eq_zero_off _ (fun i hi => not_mem_interval_of_upper_lt hi (by rw [← hj]; exact hμ))
  have hW := indexed_mass_rescale (m := m) (k := k) h_loc_18223 hr0 hr.2 hR.log_size_condition hμ.le d
  have h_le_3519 := projector_mem_unit_interval (2 ^ h) a (indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d / measure_threshold (measure_index_bound m))
  have hs : (tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ : ℝ) =
      conjugate_projector_intertwining (2 ^ h) a (indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d / measure_threshold (measure_index_bound m)) := by
    unfold tower_error_profile
    rw [profile_sequence_apply, if_neg has_matrix_derivative_at_ratio, h_loc_6707, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr h_le_3519.2), Real.coe_toNNReal _ h_le_3519.1]
  rw [hs]
  by_cases h_ne_zero_69 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_log_interval_of_le (h_loc_16951.trans hμ) h_ne_zero_69
    have h_loc_11844 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact not_mem_interval_of_upper_lt hc (by rw [← hj]; exact hμ) hmem
    have htop := binary_index_le_add hR hT α.isLt h_loc_11844
    have h_lt_145 : i₀ < is_term_binary_apply α := lt_of_lt_of_le hi₀ hti.2.1
    rw [measure_profile_eq_indicator _ hmem hi₀, measure_error_cutoff_bound hT α.isLt h_loc_11844 h_lt_145 htop, if_pos h_ne_zero_69, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨h_loc_11844, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (interval_index_unique_1 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have h_lt_50 : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := integral_error_nonneg hm (2 ^ h) a
    have hc1 := integral_error_nonneg hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := integral_error_bound_le_succ hm (2 ^ h) a
    have component_mul_projection_apply := lt_cutoff_iff_mass_gt hB hc0 hy hd
    have complex_auxiliary_function_1 := lt_cutoff_iff_mass_gt hB hc1 hy hd
    have projection_relations_vanish := lt_cutoff_iff_mass_gt hB hc1 hyi hd
    have h_loc_7085 := lt_cutoff_iff_mass_gt hB hc1 h_lt_50 hd
    have eL := lt_trace_index_iff_lt_scale_cutoff (B := measure_index_bound m) (c := integral_error_bound (measure_index_bound m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have first_period_eq : indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d ≤
        indexed_mass_bound (measure_index_bound m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      indexed_mass_antitone _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : indexed_mass_bound (measure_index_bound m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d :=
      indexed_mass_antitone _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : integral_error_bound (measure_index_bound m) (2 ^ h) ((a : ℕ) + 1) < indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have h_loc_15205 := lt_of_lt_of_le hQ first_period_eq
      rw [if_pos (eL.mpr (projection_relations_vanish.mpr h_loc_15205)), if_pos (projection_relations_vanish.mpr h_loc_15205), if_pos (component_mul_projection_apply.mpr hP), if_pos (complex_auxiliary_function_1.mpr hQ),
        projector_eq_one_of_error_le hA h_mem_2487 hQ.le]
      split_ifs <;> norm_num
    · have h_loc_23751 : ¬ integral_error_bound (measure_index_bound m) (2 ^ h) ((a : ℕ) + 1) <
          indexed_mass_bound (measure_index_bound m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt complex_auxiliary_function_1.mp hQ), if_neg (mt h_loc_7085.mp h_loc_23751)]
      by_cases h_loc_15205 : integral_error_bound (measure_index_bound m) (2 ^ h) ((a : ℕ) + 1) <
          indexed_mass_bound (measure_index_bound m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (projection_relations_vanish.mpr h_loc_15205)), if_pos (projection_relations_vanish.mpr h_loc_15205)]
        by_cases hP : integral_error_bound (measure_index_bound m) (2 ^ h) a < indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d
        · rw [if_pos (component_mul_projection_apply.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [h_le_3519.1, h_le_3519.2]
        · rw [if_neg (mt component_mul_projection_apply.mp hP), projector_eq_zero_of_le hA h_mem_2487 (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => h_loc_15205 (projection_relations_vanish.mp (eL.mp h'))), if_neg (mt projection_relations_vanish.mp h_loc_15205)]
        by_cases hP : integral_error_bound (measure_index_bound m) (2 ^ h) a < indexed_mass_bound (measure_index_bound m) (μ / (r α * wd)) d
        · rw [if_pos (component_mul_projection_apply.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [h_le_3519.1, h_le_3519.2]
        · rw [if_neg (mt component_mul_projection_apply.mp hP), projector_eq_zero_of_le hA h_mem_2487 (not_lt.mp hP)]
          simp
  · push Not at h_ne_zero_69
    rw [measure_profile_eq_zero_off _ (fun i hi => not_mem_interval_of_upper_lt hi h_ne_zero_69), if_neg (not_le.mpr h_ne_zero_69),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, indexed_weight_eq_zero_above hT α.isLt h_ne_zero_69 d, zero_div, projector_weight_zero]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (not_mem_interval_of_upper_lt (Finset.mem_Ico.mp hi).2 h_ne_zero_69), zero_mul]

end

end com_125
