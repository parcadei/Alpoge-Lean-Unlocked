module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.AnalyticFactorMobius_M64149
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def complex_invariant_value (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma analytic_at_modular_form {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modular_form_mobius_transform {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (mobius_transform a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = mobius_transform a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, mobius_transform]
  have h1 : UpperHalfPlane.ofComplex (mobius_transform a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma eisenstein_discriminant_ne_zero_1 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma exists_analytic_root {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma eisenstein_six_deriv_ne_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply eisenstein_discriminant_ne_zero_1 z
  rw [hz', h4, h]
  ring

private lemma eisenstein_four_deriv_ne_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have abv_100 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply eisenstein_discriminant_ne_zero_1 z
  rw [hz', abv_100, h]
  ring

private lemma exists_analytic_local_inverse_1 {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma modular_form_zero_comparison {fintype_matrix_fiber h_loc_3277 : ℕ} (F : ModularForm 𝒮ℒ fintype_matrix_fiber) (G : ModularForm 𝒮ℒ h_loc_3277)
    (h_loc_4649 : fintype_matrix_fiber ≠ 0) {τ₀ : ℂ} (h_loc_6163 : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (continuous_matrix_eq : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ fintype_matrix_fiber * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ fintype_matrix_fiber ∧
      μ t ^ h_loc_3277 * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ h_loc_3277 * t := by
  have hFa := analytic_at_modular_form F h_loc_6163
  have h_le_2568 := analytic_at_modular_form G h_loc_6163
  obtain ⟨n, hn, hnk⟩ := exists_analytic_root hFa hF h_loc_4649
  have form_nonneg_of_mem : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow h_loc_4649])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ h_loc_3277 with h_arg_10410
  have hga : AnalyticAt ℂ g τ₀ := h_le_2568.div (hn.pow h_loc_3277) (pow_ne_zero _ form_nonneg_of_mem)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ h_loc_3277 -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ h_loc_3277) τ₀) / (n τ₀ ^ h_loc_3277) ^ 2) τ₀ :=
      h_le_2568.differentiableAt.hasDerivAt.div (hn.pow h_loc_3277).differentiableAt.hasDerivAt
        (pow_ne_zero _ form_nonneg_of_mem)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero continuous_matrix_eq (pow_ne_zero _ form_nonneg_of_mem)) (pow_ne_zero _ (pow_ne_zero _ form_nonneg_of_mem))
  obtain ⟨τ, h_loc_878, h_le_4907, h_le_8696⟩ := exists_analytic_local_inverse_1 hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), h_loc_878,
    analyticAt_const.div (hn.comp_of_eq h_loc_878 h_le_4907) (by simpa [h_le_4907] using form_nonneg_of_mem), h_le_4907, ?_⟩
  have h_loc_6168 : ContinuousAt τ 0 := h_loc_878.continuousAt
  have has_fderiv_at_im_of_has_deriv_at : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp h_loc_6168
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [h_le_4907]; exact h_loc_6163))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq h_loc_6168 h_le_4907).eventually_ne (by simpa [h_le_4907] using form_nonneg_of_mem)
  filter_upwards [has_fderiv_at_im_of_has_deriv_at, hnt, h_le_8696] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ h_loc_3277 ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma invariants_of_zero_j_family (t : ℂ) :
    (weierstrass_curve_of_j_parameter 1728 t).c₄ = 1296 ∧ (weierstrass_curve_of_j_parameter 1728 t).c₆ = 46656 * t ∧
      (weierstrass_curve_of_j_parameter 0 t).c₄ = 1296 * t ∧ (weierstrass_curve_of_j_parameter 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem exists_analytic_curve_uniformization (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = complex_invariant_value j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ vojta_estimate_condition (weierstrass_curve_of_j_parameter j₀ t).c₄ (weierstrass_curve_of_j_parameter j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with h_arg_4263
    have h_loc_11309 : IsPrimitiveRoot ρ 3 := by
      simpa [h_arg_4263] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := h_loc_11309.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have h_le_5372 : ρ ^ 3 = 1 := h_loc_11309.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [h_arg_4263, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have h_le_5827 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : mobius_transform 0 (-1) 1 1 ρ = ρ := by
      rw [mobius_transform, div_eq_iff (by push_cast; simpa using h_le_5827)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := h_loc_11309.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modular_form_mobius_transform (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * h_le_5372
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have abv_100 : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro abv_100
      apply eisenstein_discriminant_ne_zero_1 ρ
      rw [h4, abv_100]
      ring
    obtain ⟨τ, μ, h_loc_878, h_loc_9494, h_le_4907, exi_115⟩ := modular_form_zero_comparison ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm abv_100 h4 (eisenstein_four_deriv_ne_zero hIm h4)
    refine ⟨τ, μ, h_loc_878, h_loc_9494, by rw [h_le_4907, complex_invariant_value]; simp [h_arg_4263], ?_⟩
    filter_upwards [exi_115] with t ⟨ht, hμ, h_lt_810, h_le_3820⟩
    obtain ⟨-, -, hlo_110, h_loc_21023⟩ := invariants_of_zero_j_family t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hlo_110, h_le_3820]; norm_num
    · rw [h_loc_21023, h_lt_810]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : mobius_transform 0 (-1) 1 0 I = I := by simp [mobius_transform, Complex.div_I]
    have abv_100 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modular_form_mobius_transform (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have h_loc_10120 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [h_loc_10120] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply eisenstein_discriminant_ne_zero_1 I
      rw [h4, abv_100]
      ring
    obtain ⟨τ, μ, h_loc_878, h_loc_9494, h_le_4907, exi_115⟩ := modular_form_zero_comparison ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 abv_100 (eisenstein_six_deriv_ne_zero hIm abv_100)
    refine ⟨τ, μ, h_loc_878, h_loc_9494, by rw [h_le_4907, complex_invariant_value]; simp, ?_⟩
    filter_upwards [exi_115] with t ⟨ht, hμ, h_le_3820, h_lt_810⟩
    obtain ⟨hlo_110, h_loc_21023, -, -⟩ := invariants_of_zero_j_family t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [hlo_110, h_le_3820]; norm_num
    · rw [h_loc_21023, h_lt_810]; norm_num

end Corollaries_1
