module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

theorem sum_ioc_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sum_ioc_sub_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_ioc_succ, ih]
    push_cast
    ring_nf

theorem riemann_sum_error_le {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (exists_eval_growth_lipschitz : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (exists_eval_growth_lipschitz s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_ioc_succ, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

theorem BoundedFiltration.mono {x : Mri_100 L} {R R' : ℝ} (h : BoundedFiltration x R) (le : R ≤ R') : BoundedFiltration x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem BoundedFiltration.smul {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (ξ : ℝ≥0) : BoundedFiltration (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.nnreal_zero_smul, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => const_step_eq_top (by simpa using ha), fun a ha => const_step_eq_bot_of_lt ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_bounds hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem BoundedFiltration.truncate_normalized_eq {x : Mri_100 L} {R : ℝ≥0} (h : BoundedFiltration x R) : x.prime_weight_bound_of_uniform_estimate R = x := by
  ext a
  rw [truncated_filtration_step]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem BoundedFiltration.exists_uniform_weight_power_bound {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (hR : 0 ≤ R) (hm : paired_integrals_eq_diagonal L ≤ 1) : isi_100 x ≤ R :=
  (sq_le_sq₀ (matrix_norm_nonneg x) hR).1 <| (filtration_square_le (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem transition_step_zero_le (x : Mri_100 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.modular_transition δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem BoundedFiltration.modular_transition {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) : BoundedFiltration (x.modular_transition δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((transition_step_zero_le x hδ a).trans (h.high a (by linarith)).le)

theorem BoundedFiltration.finite_range_modular_transition {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) :
    (range (x.modular_transition δ 0 hδ).step).Finite := by
  have := finite_step_range x 0 hδ (R + δ).toNNReal
  rwa [((h.modular_transition hδ).mono (Real.le_coe_toNNReal _)).truncate_normalized_eq] at this

theorem BoundedFiltration.integral_step_eq_sum_2 {x : Mri_100 L} {R δ : ℝ} (h : BoundedFiltration x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.modular_transition δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have eq_zero_of_grid_vanishing : ∀ i : ℤ, (x.modular_transition δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [rounded_filtration_step, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.modular_transition hδ).mono hK
  rw [integral_step_eq_sum hδ (r := K) (fun a => by rw [eq_zero_of_grid_vanishing, rounded_filtration_step, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, eq_zero_of_grid_vanishing]

theorem BoundedFiltration.step_integral_approximation {x : Mri_100 L} {R φ ε δ : ℝ} (h : BoundedFiltration x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (exists_eval_growth_lipschitz : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * paired_integrals_eq_diagonal L + 2 * K * ε) := by
  have int := integrable_comp_step_1 fin χ h₀ h₁
  have main := riemann_sum_error_le hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => val_mono (x.anti hab)) exists_eval_growth_lipschitz (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [val_le_total (x.step (-(K * δ))), padic_val_rat_nonneg_of_abs_le_one (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_scalar_action (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) (c : ℝ) : dist (x.represents_ultralimit_scalar_action c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, pairing_translate_left,
    pairing_translate_right, pairing_translate_left, first_moment_translate, hm]
  congr 1
  ring

theorem abs_sub_le_dist_of_normalized (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average - y.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist x y := by
  have h := pairing_sub_profile_bound (const 1) x y
  have e : isi_100 (const 1 : Mri_100 L) = 1 := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), ← pairing_self_eq_norm_sq, bilinear_form_const_left, average_const_1, hm]
    simp
  rwa [bilinear_form_const_left, bilinear_form_const_left, e, one_mul, one_mul, one_mul] at h

theorem projection_dist_le_1 (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : dist x.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.exists_maximal_ideal_of_valuation (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) y.exists_maximal_ideal_of_valuation
  have h₂ : dist x.exists_maximal_ideal_of_valuation (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) = dist x y := dist_scalar_action_1 x y _
  have h₃ : dist (y.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) y.exists_maximal_ideal_of_valuation = |y.mul_volume_ball_le_lintegral_of_circle_average - x.mul_volume_ball_le_lintegral_of_circle_average| := by
    rw [← dist_scalar_action hm y.exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, shift_shift_1]
    congr 2
    ring
  have h₄ := abs_sub_le_dist_of_normalized hm y x
  rw [dist_comm] at h₄
  linarith

end Mri_100
end Ari_102
