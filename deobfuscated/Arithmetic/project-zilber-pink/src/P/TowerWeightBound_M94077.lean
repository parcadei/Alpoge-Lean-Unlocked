module
public import P.MeasureParameterBounds_M06398
public import P.ExistsGaloisExponent_M77931
public import P.LogIntervalIndexUnique_M87695
public import P.MeasurableLogIntervalTerm_M74114
public import P.LogWindowWeightEqZero_M24022

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125

open com_125.ValuativeRankOneBounds com_125.FiniteExponentialSum_1

def tower_error_profile {g : FiniteSetWithZeroAndFinset} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (h_loc_17250 : ℝ → ℝ) (t : Tow_100 g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((conjugate_projector_intertwining A a (indexed_weight m k wd r μ d / measure_threshold (measure_index_bound m))).toNNReal +
    profile_sequence (fun ν => (conjugate_projector_intertwining A (A - 1 - α) (h_loc_17250 ν)).toNNReal) d μ + t.measure_profile L d μ)

theorem measurable_ball_weight (g : FiniteSetWithZeroAndFinset) (L m : ℕ) (ℓ wd : ℝ) : Measurable (ball_weight_function g L m ℓ wd) :=
  measurable_log_interval_term_1 _ _ _ _ _ _

theorem lipschitz_cutoff_scaled_interval {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : LipschitzCutoff (1 / 20) (interval_kernel (200 * ℓ) (1 / 20)) :=
  scaled_error_lipschitz_cutoff (by norm_num) (by norm_num) (by linarith)

theorem inv_pow_pos_and_small {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ten_101 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) ten_101

theorem ball_weight_mem_unit_interval {g : FiniteSetWithZeroAndFinset} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ ball_weight_function g L m ℓ wd μ ∧ ball_weight_function g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := inv_pow_pos_and_small hm
  unfold ball_weight_function ball_window_function log_interval_term
  split_ifs
  · exact Set.mem_Icc.mp (log_window_weight_mem_unit_interval (lipschitz_cutoff_scaled_interval hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem ball_weight_eq_zero_of_gt {g : FiniteSetWithZeroAndFinset} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (h_loc_18223 : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : ball_weight_function g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := inv_pow_pos_and_small hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 h_loc_18223
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.ball_scale_bound L / 2 := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
    have := g.beta_condition
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_loc_16733 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have weight_difference_bound : Real.log (μ / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have exh_100 : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have exc_100 := Real.log_two_gt_d9
  have height_bound_prod := mul_lt_mul_of_pos_right (lt_trans exc_100 exh_100) hP
  have hρ : (log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold log_scale_index
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold ball_weight_function ball_window_function log_interval_term ball_index
  rw [if_pos hμ0]
  refine log_window_weight_eq_zero (lipschitz_cutoff_scaled_interval hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have height_pair_one := (Set.mem_Ico.mp ht).2
  have hfl : ((log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, weight_difference_bound]
    push_cast
    linarith
  have log_height_add_le_of_finrank_le := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at log_height_add_le_of_finrank_le
  omega

theorem MeasureParameterBounds.log_width_ratio_le {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.ball_scale_bound L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.log_bound_3
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.bound_refl
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_loc_306)) hR.finite_sum_log_bound
  have hj : 1 ≤ g.ball_scale_bound L := one_le_mul_of_one_le_of_one_le hβ h_loc_306
  have h_loc_18223 : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.half_le_step
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) h_loc_18223
  have h_lt_686 : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.ball_scale_bound L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) h_lt_686)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.fourth_pow_le_power) hR.logarithmic_upper_bound
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.kappa_bound; omega)) hR.log_sum_identity
  linarith

theorem bounded_min_one_triple_sum {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b)
    (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ}

theorem tower_error_profile_le_one (m A k : ℕ) (wd r : ℝ) (h_loc_17250 : ℝ → ℝ) (t : Tow_100 g L) (α a d : ℕ) (μ : ℝ) :
    tower_error_profile m A k wd r h_loc_17250 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem tower_weight_bound (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (α a : Fin (2 ^ h)) :
    nonnegative_function_family_bound (2 * m) (tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a) := by
  have hr := hT.mem_iff_sub_const_bounded α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := normalized_indexed_weight_profile hT.m_ge hT.coordinate_weight_pos_1 hr0 hT.k_pos (2 ^ h) a
  have h2' := measurable_projector_profile_bounded (2 ^ h) (2 ^ h - 1 - α) (measurable_ball_weight g L m ℓ wd)
  have h2 : nonnegative_function_family_bound (2 * m)
      (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - α) (ball_weight_function g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (tower_constants_at hT α a α.isLt).n ≤ 2 * m := by
    rw [tower_constants_n hT α.isLt a]
    exact finite_count_bound_le_twice hT a a.isLt
  have h3 := Tow_100.measure_profile_bounded (t := tower_constants_at hT α a α.isLt) L hn
  exact bounded_min_one_triple_sum h1 h2 h3

theorem tower_error_outside_interval (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    tower_error_profile m (2 ^ h) k wd (r α) (ball_weight_function g L m ℓ wd) (tower_constants_at hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.mem_iff_sub_const_bounded α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h_loc_18223 := hT.coordinate_weight_pos_1
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.beta_condition
  have h_loc_306 := hR.logarithmic_bound_2
  have hj : g.ball_scale_bound L = g.β * g.finite_ball_bound L := rfl
  have h_lt_753 : 0 < g.ball_scale_bound L := by
    rw [hj]
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    positivity
  have h_le_538 : g.ball_scale_bound L ≤ wd :=
    le_trans (le_mul_of_one_le_right h_lt_753.le (one_le_pow₀ hm1)) hR.half_le_step
  have h_loc_685 : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_loc_18223.le par_101
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) h_loc_18223.le)
    nlinarith
  have hX : indexed_weight m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply indexed_weight_eq_zero_of_small h_loc_18223 hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left par_101 (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.finite_ball_bound L := mul_le_mul_of_nonneg_left h_loc_306 hβ.le
          _ ≤ wd := hj ▸ h_le_538
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have spe_100 := mul_le_mul_of_nonneg_right hr.1 h_loc_18223.le
      have finite_prime_condition_of_max_valuation_diff : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := indexed_weight_le_mass_bound m k h_loc_18223 hr0 μ d
      have hw : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by
        exact_mod_cast measure_index_le (by have := hT.m_ge; omega)
      rw [indexed_mass_eq_zero_of_large ?_ d] at h0
      · exact le_antisymm h0 (indexed_weight_nonneg _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 h_loc_18223)]
        have : (finite_measure_bound_3 (measure_index_bound m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 h_loc_18223.le) (by positivity) (by positivity)
        nlinarith
  have hY : profile_sequence (fun ν => (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : ball_weight_function g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.finite_ball_bound L := le_trans (by nlinarith) h_loc_306
        rw [hj]
        nlinarith
      · exact ball_weight_eq_zero_of_gt (by have := hT.m_ge; omega) (by linarith [hR.log_bound_3]) h_loc_18223 (by linarith)
    simp only [profile_sequence]
    split_ifs <;> simp [hφ, projector_zero]
  have int_109 : (tower_constants_at hT α a α.isLt).measure_profile L d μ = 0 := by
    unfold Tow_100.measure_profile
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.beta_lt_of_mem_band hmem) (not_lt.mpr hμ)
      · have h1 := g.le_exp_of_mem_earlier_band (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.ball_scale_bound L := rfl
        linarith
    · rfl
  unfold tower_error_profile
  rw [hX, hY, int_109]
  simp [projector_zero]

end

end com_125
