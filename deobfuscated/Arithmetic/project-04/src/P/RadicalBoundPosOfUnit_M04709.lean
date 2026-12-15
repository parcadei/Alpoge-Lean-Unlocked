import P.AnalyticLocalSection_M37608

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.SmoothLinearization

variable {N : ℕ}

private lemma directional_form_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

private lemma twice_differentiable_of_smooth {ψ : Space_1 N → ℝ} (hψ : field_point_condition ψ) {y : Space_1 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma block_weight_smul_eq (hL : matrix_analyticity_hypothesis) {ψ : Space_1 N → ℝ} (hψ : field_point_condition ψ) {y : Space_1 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space_1 N) : mem_weight_subgroup_of_block_diagonal ψ (c • y) (c • V) = mem_weight_subgroup_of_block_diagonal ψ y V := by
  set L : Space_1 N →L[ℂ] Space_1 N := c • ContinuousLinearMap.id ℂ (Space_1 N) with h_loc_21268
  have h_loc_23182 : ∀ z, L z = c • z := fun z => by simp [h_loc_21268]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [h_loc_23182, hψ.2 c z hc]
  have key := hL.2.1 (Space_1 N) (Space_1 N) ψ L y V (by rw [h_loc_23182]; exact twice_differentiable_of_smooth hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, h_loc_23182, h_loc_23182] at key
  exact key.symm

private lemma weight_invariant_under_scalar_translate (hL : matrix_analyticity_hypothesis) {ψ : Space_1 N → ℝ} (hψ : field_point_condition ψ) {y : Space_1 N}
    (hy : y ≠ 0) (a : ℂ) (V : Space_1 N) : mem_weight_subgroup_of_block_diagonal ψ y (a • y + V) = mem_weight_subgroup_of_block_diagonal ψ y V := by
  set Φ : ℂ × ℂ → Space_1 N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → Space_1 N := fun q => y + q.2 • V with hP
  have h_cont_57 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have h_loc_13041 : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have h_analytic_2 : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have h_loc_3015 : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (Space_1 N) ψ Φ 0 (a, 1) (by rw [h_loc_3015]; exact twice_differentiable_of_smooth hψ hy) h_analytic_2
  have e2 := hL.2.1 (ℂ × ℂ) (Space_1 N) ψ P 0 (a, 1) (by rw [hP0]; exact twice_differentiable_of_smooth hψ hy) hPa
  rw [h_cont_57.fderiv, h_loc_3015] at e1
  rw [h_loc_13041.fderiv, hP0] at e2
  have exi_115 : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have eva_108 : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [eva_108] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have spe_100 := directional_form_congr exi_115 (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, spe_100]

private lemma norm_sq_le_coordinate_bound (V : Space_1 N) : ‖V‖ ^ 2 ≤ exists_bounded_radical_certificate V := by
  have h0 : 0 ≤ exists_bounded_radical_certificate V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (exists_bounded_radical_certificate V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = exists_bounded_radical_certificate V := Real.sq_sqrt h0

private lemma quadratic_value_smul_eq_sq_mul (c : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (c • y) = ‖c‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma star_dot_self_eq_1 (y : Space_1 N) : star y ⬝ᵥ y = (exists_bounded_radical_certificate y : ℂ) := by
  simp only [dotProduct, exists_bounded_radical_certificate, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem abs_weight_le_fiber_integral (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {N : ℕ} (ψ : Space_1 N → ℝ)
    (hψ : field_point_condition ψ) : ∃ K : ℝ, ∀ y : Space_1 N, y ≠ 0 → ∀ V, |mem_weight_subgroup_of_block_diagonal ψ y V| ≤ K * measurable_fiber_integral_sum y V := by
  set S : Set (Space_1 N) := {y | exists_bounded_radical_certificate y = 1} with h_loc_17124
  have h_loc_16538 : Continuous (fun y : Space_1 N => exists_bounded_radical_certificate y) := by
    unfold exists_bounded_radical_certificate; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq h_loc_16538 continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : Space_1 N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (norm_sq_le_coordinate_bound y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [h_loc_17124, h0, exists_bounded_radical_certificate] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have h_loc_20819 : ∀ y ∈ S, ∀ W : Space_1 N, |mem_weight_subgroup_of_block_diagonal ψ y W| ≤ M / 2 * exists_bounded_radical_certificate W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have h_le_4102 : ‖(I • W : Space_1 N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← h_le_4102]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := norm_sq_le_coordinate_bound W
    have h_loc_1296 : mem_weight_subgroup_of_block_diagonal ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [h_loc_1296, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * exists_bounded_radical_certificate W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * exists_bounded_radical_certificate W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * exists_bounded_radical_certificate W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h_mem_2538 : ∀ y ∈ S, ∀ V : Space_1 N, |mem_weight_subgroup_of_block_diagonal ψ y V| ≤ M / 2 * measurable_fiber_integral_sum y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have h_loc_14619 : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, star_dot_self_eq_1, show exists_bounded_radical_certificate y = 1 from hy]
      simp [a]
    have h_loc_17407 : measurable_fiber_integral_sum y V = exists_bounded_radical_certificate W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [measurable_fiber_integral_sum, h_loc_14619, norm_zero, show exists_bounded_radical_certificate y = 1 from hy]
      ring
    rw [h_loc_17407, hVW, weight_invariant_under_scalar_translate hL hψ hy0]
    exact h_loc_20819 y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := radical_bound_pos_of_unit hy
  set r := Real.sqrt (exists_bounded_radical_certificate y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_mem_2362 : c • y ∈ S := by
    show exists_bounded_radical_certificate (c • y) = 1
    rw [quadratic_value_smul_eq_sq_mul]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := block_weight_smul_eq hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact h_mem_2538 _ h_mem_2362 _

end w_arith.Hyperbolic_1.SmoothLinearization
