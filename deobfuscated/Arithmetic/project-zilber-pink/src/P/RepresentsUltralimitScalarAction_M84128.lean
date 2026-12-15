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
  simp only [Pi.add_apply, id, real_scale_profile, weighted_real_kernel, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id := ⟨monotone_id, 1, fun t => by simp⟩

theorem measure_backward_orbit (a : ℝ) (k : ℝ≥0) : ThresholdIndexedPath (weighted_real_kernel a k) := by
  refine ⟨fun s t h => by unfold weighted_real_kernel; gcongr, k, fun t => ?_⟩
  have m := truncation_bounds (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem polynomial_backward_orbit_real_scale_profile (a : ℝ) (k : ℝ≥0) : ThresholdIndexedPath (real_scale_profile a k) := by
  refine ⟨fun s t h => by unfold real_scale_profile; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (measure_parts_add_eq_id (a := a) (k := k)) t
  have m := truncation_bounds (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem scale_map_lipschitz_one (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (real_scale_profile a k) := by
  rw [show real_scale_profile a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : Mri_100 L := comp (weighted_real_kernel a k) (measure_backward_orbit a k) y

def com_108 (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : Mri_100 L := comp (real_scale_profile a k) (polynomial_backward_orbit_real_scale_profile a k) y

theorem comap_add_mid_eq_self (a : ℝ) (k : ℝ≥0) (y : Mri_100 L) : com_108 a k y ⊞₂ mid a k y = y := by
  rw [add_eq_witt_sum, com_108, mid,
    IntegralBounds_1.filtration_sum_comp_eq_comp_add _ _ _ _ (measure_parts_add_eq_id ▸ polynomial_backward_orbit_id)]
  simp only [measure_parts_add_eq_id, Mri_100.comp_id_1]

theorem mid_step (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact IntegralBounds_1.step_comp_eq_top _ _ fun b => h₀.trans (truncation_bounds b).1
  · refine IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_
    simp only [weighted_real_kernel, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact IntegralBounds_1.step_comp_eq_bot _ _ fun b => (truncation_bounds b).2.trans_lt (not_le.1 h₁)

theorem shift_filtration_step (c : ℝ) : (com_108 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold com_108
  have := k.coe_nonneg
  split_ifs <;> refine IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_ <;>
    simp only [real_scale_profile, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem residual_filtration_step (T : L) (c : ℝ) :
    (k • algebraic_independent_of_adjoin_eq_top T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [smul_eq_left_mul_matrix, unitriangular_reduction_step, ite_eq_left rfl, const_step, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [smul_step_bounds hk, single_step_apply]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem mid_bounded_filtration : (mid a k y).BoundedFiltration k where
  low c hc := by rw [mid_step, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [mid_step, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem bounded_filtration_comap {r : ℝ} (h : y.BoundedFiltration r) : (com_108 a k y).BoundedFiltration (r + k) where
  low c hc := by rw [shift_filtration_step]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [shift_filtration_step]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem bounded_filtration_smul {r c s : ℝ} (h : y.BoundedFiltration r) (hc : |c| ≤ s) :
    (y.represents_ultralimit_scalar_action c).BoundedFiltration (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [shift_step]; exact h.low _ (by linarith),
    fun b hb => by rw [shift_step]; exact h.high _ (by linarith)⟩

theorem comap_dist_le (u v : Mri_100 L) : dist (com_108 a k u) (com_108 a k v) ≤ dist u v := by
  simpa [com_108] using (Mri_100.lipschitz_with_comp (polynomial_backward_orbit_real_scale_profile a k) (scale_map_lipschitz_one a k)).dist_le_mul u v

theorem step_difference_square_bound {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • algebraic_independent_of_adjoin_eq_top (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have norm_kronecker_eq_mul : ThresholdIndexedPath ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • algebraic_independent_of_adjoin_eq_top (y.step j) = comp ψ norm_kronecker_eq_mul y := by
    ext c
    rw [residual_filtration_step]
    split_ifs with hc hc'
    · exact (IntegralBounds_1.step_comp_eq_top _ _ fun b => hc.trans (hψ b).1).symm
    · refine (IntegralBounds_1.step_comp_of_threshold _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (IntegralBounds_1.step_comp_eq_bot _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, Mri_100.dist_comp_sq_eq_integral, ← PrimeLocalAnalysis.ModularMatrixActions.measure_ico_eq_sub y (by linarith)]
  calc ∫ t, (weighted_real_kernel a k t - ψ t) ^ 2 ∂y.exists_computable_theta_level
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.exists_computable_theta_level := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [weighted_real_kernel, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def filtration_comparison_1 (y u : Mri_100 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem mid_measure_condition : filtration_comparison_1 y (mid a k y) := fun c => by
  rw [mid_step]
  split_ifs <;> simp

theorem comap_measure_bound : filtration_comparison_1 y (com_108 a k y) := fun c => by
  rw [shift_filtration_step]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem filtration_comparison_1.represents_ultralimit_scalar_action (h : filtration_comparison_1 y u) (c : ℝ) : filtration_comparison_1 y (u.represents_ultralimit_scalar_action c) := fun d => by
  rw [shift_step]
  exact h _

theorem filtration_comparison_1.filtration_pair_of_submodule_family (h : filtration_comparison_1 y u) (h' : filtration_comparison_1 y v) : filtration_pair_condition_1 u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem dist_approximation_le_1 {r : ℝ≥0} (h : v.BoundedFiltration r) (u : Mri_100 L) : dist u (u.prime_weight_bound_of_uniform_estimate r) ≤ 2 * dist u v :=
  dist_truncation_le_twice_1 h

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
