module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

theorem sum_ioc_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem sum_ioc_sub_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_ioc_succ, ih]; push_cast; ring_nf

theorem riemann_sum_error_le {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (exists_eval_growth_lipschitz : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, sum_ioc_succ,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (exists_eval_growth_lipschitz t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

private theorem le_mul_ceil_div {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem ceil_mesh_lt {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem BoundedFiltration.mono {x : Mri_100 L} {R R' : ℝ} (h : BoundedFiltration x R) (le : R ≤ R') : BoundedFiltration x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem BoundedFiltration.smul {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (ξ : ℝ≥0) : BoundedFiltration (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.nnreal_zero_smul]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [zero_step] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_bounds hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem BoundedFiltration.truncate_normalized_eq {x : Mri_100 L} {R : ℝ≥0} (h : BoundedFiltration x R) : x.prime_weight_bound_of_uniform_estimate R = x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [truncated_filtration_step]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem BoundedFiltration.exists_uniform_weight_power_bound {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (hR : 0 ≤ R) (hm : paired_integrals_eq_diagonal L ≤ 1) :
    isi_100 x ≤ R := by
  nlinarith [matrix_norm_nonneg x, filtration_square_le (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem transition_step_zero_le (x : Mri_100 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.modular_transition δ 0 hδ).step a ≤ x.step a := by
  rw [rounded_filtration_step, zero_add, sub_zero]
  exact x.anti (le_mul_ceil_div hδ a)

theorem BoundedFiltration.modular_transition {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) :
    BoundedFiltration (x.modular_transition δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [rounded_filtration_step, zero_add, sub_zero]
  · exact h.low _ (by linarith [ceil_mesh_lt hδ a])
  · exact h.high _ (by linarith [le_mul_ceil_div hδ a])

theorem BoundedFiltration.finite_range_modular_transition {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) :
    (range (x.modular_transition δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [rounded_filtration_step, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem BoundedFiltration.integral_step_eq_sum_2 {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.modular_transition δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.modular_transition hδ
  rw [integral_step_eq_sum hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [rounded_filtration_step, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [rounded_filtration_step, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem BoundedFiltration.step_integral_approximation {x : Mri_100 L} {R φ ε δ : ℝ} (h : BoundedFiltration x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (exists_eval_growth_lipschitz : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * paired_integrals_eq_diagonal L + 2 * K * ε) := by
  have h_le_6700 : 0 ≤ (K : ℝ) * δ := by positivity
  have H := riemann_sum_error_le hδ hφ
    (fun a b => (integrable_comp_step_1 fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => val_mono (x.anti hab)) exists_eval_growth_lipschitz (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold paired_integrals_eq_diagonal
  gcongr
  exact sub_le_self _ (padic_val_rat_nonneg_of_abs_le_one _)

theorem dist_scalar_action (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) (c : ℝ) : dist (x.represents_ultralimit_scalar_action c) x = |c| := by
  have hsq : dist (x.represents_ultralimit_scalar_action c) x ^ 2 = c ^ 2 := by
    rw [frame_dist_sq_eq_integral, theta_translate_left, joint_measure_self_eq_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, measure_real_univ, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_sub_le_dist_of_normalized (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist x y := by
  have : IsProbabilityMeasure (theta_add_two_smul x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using pair_measure_univ x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (theta_add_two_smul x y) := (fst_mem_lp_two x y).sub (mem_lp_snd x y)
  have wed_100 := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (theta_add_two_smul x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at wed_100
  rw [← Real.sqrt_sq dist_nonneg, frame_dist_sq_eq_integral, eq_integral_fst x y, integral_snd_eq x y,
    ← integral_sub (integrable_fst_joint_measure x y) (integrable_snd_1 x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at wed_100
  linarith

theorem projection_dist_le_1 (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ≤ 2 * dist x y := by
  have e : y.exists_maximal_ideal_of_valuation = (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)).represents_ultralimit_scalar_action (x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average) := by
    rw [shift_shift_1, Mri_100.exists_maximal_ideal_of_valuation]; ring_nf
  calc dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ≤ dist x.exists_maximal_ideal_of_valuation (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) + dist (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) y.exists_maximal_ideal_of_valuation :=
        dist_triangle _ _ _
    _ = dist x y + |x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [Mri_100.exists_maximal_ideal_of_valuation, dist_scalar_action_1, e, dist_comm (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)), dist_scalar_action hm]
    _ ≤ 2 * dist x y := by linarith [abs_sub_le_dist_of_normalized hm x y]

end Mri_100
end Ari_102
