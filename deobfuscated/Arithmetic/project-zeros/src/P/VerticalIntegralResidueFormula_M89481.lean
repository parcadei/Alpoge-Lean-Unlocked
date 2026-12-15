module

public import P.ComplexKernel_M82095
public import P.IntegrablePoissonKernelAndIntegral_M64080
public import P.ComplexKernelNormLe_M17202

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem FiniteComplexExpansion.vertical_integral_residue_formula (D : FiniteComplexExpansion sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (2 + t * I) =
      complex_kernel_3 ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := complex_kernel_3 ξ h 1 / Fintype.card G with hc
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.evaluate_complex_expansion σ ξ h s =
      FiniteGroupAnalysis.complex_expansion_term D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 det_eq_weight_two_minor
    have h_ne_zero_630 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold FiniteComplexExpansion.evaluate_complex_expansion FiniteGroupAnalysis.complex_expansion_term
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have h_loc_17868 : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.evaluate_complex_expansion σ ξ h (x + t * I) =
      FiniteGroupAnalysis.complex_expansion_term D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine exists_ad_nilpotent_eigenvector_of_row_pairings _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, h_arg_2826, hM⟩ := FiniteGroupAnalysis.vertical_line_integral_values
  obtain ⟨hle_122, h_arg_14058, hH⟩ := FiniteGroupAnalysis.expansion_integral_shift D σ hξ hh
  have e2 : ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (2 + t * I) =
      (∫ t : ℝ, FiniteGroupAnalysis.complex_expansion_term D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add hle_122 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_loc_17868 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have h_loc_18621 : ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, FiniteGroupAnalysis.complex_expansion_term D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add h_arg_14058 (h_arg_2826.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := h_loc_17868 (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, h_loc_18621, hH]
  linear_combination c * hM

end ExtendedRiemannHypothesis_1
