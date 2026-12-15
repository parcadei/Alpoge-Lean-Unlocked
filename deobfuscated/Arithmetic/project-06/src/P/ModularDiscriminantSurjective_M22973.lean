module
public import P.ModularDiscriminantSmul_M92674
public import P.HasDerivAtModularJ_M27299
public import P.ComplexMatrixGroupProperty_M08146

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma modular_discriminant_of_complex_coe (τ : ℍ) : modular_discriminant (ofComplex (τ : ℂ)) = modular_discriminant τ := by
  rw [ofComplex_apply]

private lemma modular_discriminant_analytic_on :
    AnalyticOnNhd ℂ (fun z : ℂ => modular_discriminant (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (has_deriv_at_modular_j ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma log_norm_modular_discriminant_unbounded (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖modular_discriminant τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := le_max_left _ _
  have height_pair_one : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have has_fderiv_at_im_of_has_deriv_at : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := complex_matrix_group_property τ hfd
  rw [has_fderiv_at_im_of_has_deriv_at] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma modular_discriminant_range_open : IsOpen (Set.range modular_discriminant) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases modular_discriminant_analytic_on.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := log_norm_modular_discriminant_unbounded (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [modular_discriminant_of_complex_coe] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => modular_discriminant (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range modular_discriminant := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, modular_discriminant_of_complex_coe τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma modular_discriminant_range_closed : IsClosed (Set.range modular_discriminant) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have h_loc_12867 : ∀ n, modular_discriminant (σ n) = x n := fun n => by rw [hσ, modular_discriminant_smul, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have analytic_geometry : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (complex_matrix_group_property (σ n) (hg n))).1
    have exh_100 : log⁺ ‖modular_discriminant (σ n)‖ ≤ log⁺ B := by
      rw [h_loc_12867]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have twisted_real_part_cosine_bound := (hg n).2
    have h_cont_6 : |(σ n : ℂ).re| ≤ 1 / 2 := twisted_real_part_cosine_bound
    have h_cont_127 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => modular_discriminant (σ (φ n))) atTop (𝓝 (modular_discriminant τ₀)) := by
    have hc := (has_deriv_at_modular_j τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, modular_discriminant_of_complex_coe] using hc
  have h₂ : Tendsto (fun n => modular_discriminant (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, h_loc_12867] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem modular_discriminant_surjective : Function.Surjective modular_discriminant :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨modular_discriminant_range_closed, modular_discriminant_range_open⟩
    (Set.range_nonempty modular_discriminant))

end Corollaries_1
