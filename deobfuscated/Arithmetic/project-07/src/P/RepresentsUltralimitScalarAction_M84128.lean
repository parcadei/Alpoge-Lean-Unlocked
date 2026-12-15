module

public import P.CoefficientBoundOfAlgebraicIndependenc_M31496
import P.BoundOfDisjointPrimeSupports_M79233
import P.UltraproductOrderHomTransfer_M96664

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.NumberFieldApproximationData
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L] {a : ℝ} {k : ℝ≥0} {y u v : Mri_100 L}

def weighted_real_kernel (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def real_scale_profile (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem truncation_bounds (t : ℝ) : 0 ≤ weighted_real_kernel a k t ∧ weighted_real_kernel a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem measure_parts_add_eq_id : real_scale_profile a k + weighted_real_kernel a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, real_scale_profile, weighted_real_kernel, id, min_def, max_def]
  split_ifs <;> linarith

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id := ⟨monotone_id, 1, fun t => by simp⟩

theorem measure_backward_orbit (a : ℝ) (k : ℝ≥0) : ThresholdIndexedPath (weighted_real_kernel a k) := by
  refine ⟨fun s t h => by unfold weighted_real_kernel; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (truncation_bounds t).1]
  exact (truncation_bounds t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem polynomial_backward_orbit_real_scale_profile (a : ℝ) (k : ℝ≥0) : ThresholdIndexedPath (real_scale_profile a k) := by
  refine ⟨fun s t h => by unfold real_scale_profile; gcongr, 1 + k, fun t => ?_⟩
  have sum : real_scale_profile a k t + weighted_real_kernel a k t = t := congrFun measure_parts_add_eq_id t
  obtain ⟨h₀, h₁⟩ := truncation_bounds (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem scale_map_lipschitz_one (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (real_scale_profile a k) := by
  have exists_eval_growth_lipschitz := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at exists_eval_growth_lipschitz

def mid (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : Mri_100 L := comp (weighted_real_kernel a k) (measure_backward_orbit a k) y

def com_108 (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : Mri_100 L := comp (real_scale_profile a k) (polynomial_backward_orbit_real_scale_profile a k) y

theorem comap_add_mid_eq_self (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : com_108 a k y ⊞₂ mid a k y = y := by
  rw [com_108, mid, comp_add_distrib _ _ _ _ (measure_parts_add_eq_id ▸ polynomial_backward_orbit_id)]
  simpa only [measure_parts_add_eq_id] using comp_id_1 polynomial_backward_orbit_id y

theorem mid_step (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntegralBounds_1.step_comp_eq_top _ _ fun b => h₀.trans (truncation_bounds b).1
  · refine IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_
    simp only [weighted_real_kernel, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntegralBounds_1.step_comp_eq_bot _ _ fun b => (truncation_bounds b).2.trans_lt (not_le.1 h₁)

theorem shift_filtration_step (c : ℝ) : (com_108 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_
    simp only [real_scale_profile, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_
    simp only [real_scale_profile, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem residual_filtration_step (T : L) (c : ℝ) : (k • algebraic_independent_of_adjoin_eq_top T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [MetricCone.nnreal_zero_smul, zero_step]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [smul_step_bounds hk, single_step_apply, div_le_iff₀ pos, zero_mul, one_mul]

theorem mid_bounded_filtration : (mid a k y).BoundedFiltration k where
  low c hc := by rw [mid_step, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [mid_step, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem bounded_filtration_comap {r : ℝ} (h : y.BoundedFiltration r) : (com_108 a k y).BoundedFiltration (r + k) where
  low c hc := by
    rw [shift_filtration_step]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [shift_filtration_step]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem bounded_filtration_smul {r c s : ℝ} (h : y.BoundedFiltration r) (hc : |c| ≤ s) : (y.represents_ultralimit_scalar_action c).BoundedFiltration (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem comap_dist_le (u v : Mri_100 L) : dist (com_108 a k u) (com_108 a k v) ≤ dist u v := by
  simpa only [com_108, NNReal.coe_one, one_mul] using
    (lipschitz_with_comp (polynomial_backward_orbit_real_scale_profile a k) (scale_map_lipschitz_one a k)).dist_le_mul u v

theorem step_difference_square_bound {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • algebraic_independent_of_adjoin_eq_top (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have norm_kronecker_eq_mul : ThresholdIndexedPath fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump_1 : k • algebraic_independent_of_adjoin_eq_top (y.step j) = comp _ norm_kronecker_eq_mul y := by
    ext c
    rw [residual_filtration_step]
    split_ifs with c₀ c₁
    · exact (IntegralBounds_1.step_comp_eq_top _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntegralBounds_1.step_comp_of_threshold _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntegralBounds_1.step_comp_eq_bot _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump_1, mid, dist_comp_sq_eq_integral, ← PrimeLocalAnalysis.ModularMatrixActions.measure_ico_eq_sub y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := truncation_bounds (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [weighted_real_kernel, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [weighted_real_kernel, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def filtration_comparison_1 (y u : Mri_100 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem mid_measure_condition : filtration_comparison_1 y (mid a k y) := fun c => by
  rw [mid_step]
  split_ifs <;> simp

theorem comap_measure_bound : filtration_comparison_1 y (com_108 a k y) := fun c => by
  rw [shift_filtration_step]
  split_ifs <;> simp

theorem filtration_comparison_1.represents_ultralimit_scalar_action (h : filtration_comparison_1 y u) (c : ℝ) : filtration_comparison_1 y (u.represents_ultralimit_scalar_action c) := fun _ => h _

theorem filtration_comparison_1.filtration_pair_of_submodule_family (h : filtration_comparison_1 y u) (h' : filtration_comparison_1 y v) : filtration_pair_condition_1 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem dist_approximation_le_1 {r : ℝ≥0} (h : v.BoundedFiltration r) (u : Mri_100 L) : dist u (u.prime_weight_bound_of_uniform_estimate r) ≤ 2 * dist u v := by
  have short := (lipschitz_scaled_projection r).dist_le_mul u v
  rw [h.truncate_normalized_eq, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.prime_weight_bound_of_uniform_estimate r) v]

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
