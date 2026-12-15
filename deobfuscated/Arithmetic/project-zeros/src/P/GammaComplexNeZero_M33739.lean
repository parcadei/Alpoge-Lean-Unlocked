module

public import P.Statement_M62342
public import P.IdealCharacterData_M79029
public import P.DedekindZetaCondition_M87040
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace DiscriminantAnalysis

variable (K : Type) [Field K] [NumberField K]

theorem complex_abs_discr_ne_zero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def number_field_analytic_factor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem differentiable_archimedean_factor : Differentiable ℂ (number_field_analytic_factor K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (complex_abs_discr_ne_zero K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem archimedean_factor_zero : number_field_analytic_factor K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold number_field_analytic_factor
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem gamma_complex_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem archimedean_factor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : number_field_analytic_factor K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => complex_abs_discr_ne_zero K h.1
  unfold number_field_analytic_factor
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (gamma_complex_ne_zero hs)))

end DiscriminantAnalysis

open DiscriminantAnalysis

theorem proved_ExtendedRiemannHypothesis_Statement (int_109 : dirichlet_series_condition) (h_loc_1282 : com_125.dedekind_zeta_condition_1) : Statement_3 := by
  intro K _ _
  obtain ⟨ξ, h_diff_10, h_loc_24765, hξ⟩ := int_109 K
  obtain ⟨W, h_loc_999, h_loc_15393, h_loc_8593⟩ := h_loc_1282 K
  set H : ℂ → ℂ := fun s => ξ s * number_field_analytic_factor K s with hH
  have h_loc_20960 : Differentiable ℂ H := h_diff_10.mul (differentiable_archimedean_factor K)
  have h_ne_zero_173 : H 0 = 0 := by simp [hH, archimedean_factor_zero]
  have h_le_7113 : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, h_ne_zero_173, sub_zero, sub_zero]
  have h_diff_52 : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 h_loc_20960.differentiableOn)
  have twisted_real_part_cosine_bound : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have h_ne_zero_1215 : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at h_ne_zero_1215
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => complex_abs_discr_ne_zero K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos h_ne_zero_1215
    have hC := gamma_complex_ne_zero h_ne_zero_1215
    rw [h_le_7113 s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold number_field_analytic_factor
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have h_analytic_53 : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := h_loc_999.analyticOnNhd hU
  have h_mem_1674 : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    h_diff_52.differentiableOn.analyticOnNhd hU
  have exi_115 : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [twisted_real_part_cosine_bound s hs, h_loc_15393 s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    h_mem_1674.eqOn_of_preconnected_of_eventuallyEq h_analytic_53 (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) exi_115
  have eva_108 : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact h_loc_8593 s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [h_le_7113 s hs0, div_eq_zero_iff] at h
    have h_ne_zero_246 : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (archimedean_factor_ne_zero_of_re_pos K hs)
      · exact absurd h hs0
    rw [h_le_7113 _ h1s]
    simp [hH, h_loc_24765, h_ne_zero_246]
  refine ⟨dslope H 0, h_diff_52, twisted_real_part_cosine_bound, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (eva_108 (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (eva_108 s hgt)

end ExtendedRiemannHypothesis_1.ideal_growth_bound
