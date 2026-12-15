import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ValuativeRankOneBounds_M62595

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace AnalyticFieldExtensions_1.Z.ZetaAnalysis

noncomputable section

theorem has_deriv_at_q_param (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem two_pi_mul_i_ne_zero : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem normalized_deriv_eq_cusp_deriv_mul {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (has_deriv_at_q_param τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ two_pi_mul_i_ne_zero, mul_one]

theorem analytic_at_cusp_zero_1 {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem normalized_deriv_tendsto_zero {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (analytic_at_cusp_zero_1 hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (normalized_deriv_eq_cusp_deriv_mul hper hdiff τ).symm)

theorem tendsto_at_infty_cusp_function {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((analytic_at_cusp_zero_1 hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem eisenstein_two_periodic : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem eisenstein_two_cusp_differentiable (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos eisenstein_two_periodic E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem cusp_function_eisenstein_two_zero : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (analytic_at_cusp_zero_1 eisenstein_two_cusp_differentiable) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem modular_form_periodic_one {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem differentiable_at_cusp_function {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem cusp_function_eisenstein_zero {k : ℕ} (hk : 3 ≤ k) (valuation_condition_of_analytic_hypotheses : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (analytic_at_cusp_zero_1 (differentiable_at_cusp_function _)) (modular_form_periodic_one _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (analytic_at_cusp_zero_1 (differentiable_at_cusp_function _)) (modular_form_periodic_one _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk valuation_condition_of_analytic_hypotheses

theorem slash_invariant_eq_zero_of_cusp {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := modular_form_periodic_one f
  have han := analytic_at_cusp_zero_1 (differentiable_at_cusp_function f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem imaginary_unit_cube : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem has_deriv_at_denom_correction (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem modular_form_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem modular_form_transform {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (modular_form_slash f γ) z
  rwa [SL_slash_apply] at h

def pow_ratio_bounds_of_mul_eq : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def prod_ratio_le_of_pointwise_le : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def lift_compatibility_of_intertwining : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem complex_cancellation {d c e2 h_arg_2831 finite_prime_condition_of_max_valuation_diff A B exists_small_kernel_vector_3 : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : h_arg_2831 - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : exists_small_kernel_vector_3 * (d ^ 4)⁻¹ = finite_prime_condition_of_max_valuation_diff) :
    (A - (B ^ 2 - exists_small_kernel_vector_3) / 12) * (d ^ 4)⁻¹ = h_arg_2831 - (e2 ^ 2 - finite_prime_condition_of_max_valuation_diff) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - exists_small_kernel_vector_3) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + exists_small_kernel_vector_3 * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, imaginary_unit_cube]
  ring

theorem slash_weight_four_invariant (γ : SL(2, ℤ)) : pow_ratio_bounds_of_mul_eq ∣[(4 : ℤ)] γ = pow_ratio_bounds_of_mul_eq := by
  funext z
  rw [SL_slash_apply]
  have has_matrix_derivative_at_ratio : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((has_deriv_at_denom_correction γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := modular_form_transform E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have finite_prime_condition_of_max_valuation_diff : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_loc_20452 : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [h_loc_20452] at h2
  rw [finite_prime_condition_of_max_valuation_diff] at h3 ⊢
  push_cast at h2
  unfold pow_ratio_bounds_of_mul_eq
  exact complex_cancellation (c := ((γ 1 0 : ℤ) : ℂ)) has_matrix_derivative_at_ratio (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem slash_weight_six_invariant (γ : SL(2, ℤ)) : prod_ratio_le_of_pointwise_le ∣[(6 : ℤ)] γ = prod_ratio_le_of_pointwise_le := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (modular_form_slash E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have abv_100 := modular_form_transform E₆ γ z
  unfold prod_ratio_le_of_pointwise_le
  push_cast at hs abv_100 ⊢
  norm_num at hs abv_100 ⊢
  linear_combination hs + abv_100 / 3

theorem mdiff_weight_four : MDiff pow_ratio_bounds_of_mul_eq := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem eisenstein_two_tendsto_one : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := tendsto_at_infty_cusp_function eisenstein_two_periodic eisenstein_two_cusp_differentiable
  rwa [cusp_function_eisenstein_two_zero] at h

theorem eisenstein_even_tendsto_one {k : ℕ} (hk : 3 ≤ k) (valuation_condition_of_analytic_hypotheses : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := tendsto_at_infty_cusp_function (modular_form_periodic_one (E hk)) (differentiable_at_cusp_function (E hk))
  rwa [cusp_function_eisenstein_zero hk valuation_condition_of_analytic_hypotheses] at h

theorem tendsto_weight_four_at_cusp : Tendsto pow_ratio_bounds_of_mul_eq atImInfty (𝓝 0) := by
  have h := (normalized_deriv_tendsto_zero eisenstein_two_periodic eisenstein_two_cusp_differentiable).sub
    (((eisenstein_two_tendsto_one.pow 2).sub (eisenstein_even_tendsto_one (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem slash_weight_eight_invariant (γ : SL(2, ℤ)) : lift_compatibility_of_intertwining ∣[(8 : ℤ)] γ = lift_compatibility_of_intertwining := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (modular_form_slash E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := modular_form_transform E₄ γ z
  unfold lift_compatibility_of_intertwining
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have h_loc_23963 := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + h_loc_23963 / 2

theorem mdiff_weight_six : MDiff prod_ratio_le_of_pointwise_le := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem mdiff_weight_eight : MDiff lift_compatibility_of_intertwining := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem eisenstein_four_tendsto_one : Tendsto (⇑E₄) atImInfty (𝓝 1) := eisenstein_even_tendsto_one _ ⟨2, rfl⟩

theorem eisenstein_six_tendsto_one : Tendsto (⇑E₆) atImInfty (𝓝 1) := eisenstein_even_tendsto_one _ ⟨3, rfl⟩

theorem tendsto_weight_six_at_cusp : Tendsto prod_ratio_le_of_pointwise_le atImInfty (𝓝 0) := by
  have h := ((normalized_deriv_tendsto_zero (modular_form_periodic_one E₄) (differentiable_at_cusp_function E₄)).sub
    ((eisenstein_two_tendsto_one.const_mul (4 * 12⁻¹)).mul eisenstein_four_tendsto_one)).add (eisenstein_six_tendsto_one.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem tendsto_weight_eight_at_cusp : Tendsto lift_compatibility_of_intertwining atImInfty (𝓝 0) := by
  have h := ((normalized_deriv_tendsto_zero (modular_form_periodic_one E₆) (differentiable_at_cusp_function E₆)).sub
    ((eisenstein_two_tendsto_one.const_mul (6 * 12⁻¹)).mul eisenstein_six_tendsto_one)).add ((eisenstein_four_tendsto_one.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem weight_four_form_eq_zero : pow_ratio_bounds_of_mul_eq = 0 := slash_invariant_eq_zero_of_cusp (k := 4) (by norm_num) pow_ratio_bounds_of_mul_eq slash_weight_four_invariant mdiff_weight_four tendsto_weight_four_at_cusp

theorem weight_six_form_eq_zero : prod_ratio_le_of_pointwise_le = 0 := slash_invariant_eq_zero_of_cusp (k := 6) (by norm_num) prod_ratio_le_of_pointwise_le slash_weight_six_invariant mdiff_weight_six tendsto_weight_six_at_cusp

theorem weight_eight_form_eq_zero : lift_compatibility_of_intertwining = 0 := slash_invariant_eq_zero_of_cusp (k := 8) (by norm_num) lift_compatibility_of_intertwining slash_weight_eight_invariant mdiff_weight_eight tendsto_weight_eight_at_cusp

theorem polynomial_index_condition_holds_1 : residue_comparison_index_condition := by
  intro τ
  have a := congrFun weight_four_form_eq_zero τ
  have b := congrFun weight_six_form_eq_zero τ
  have c := congrFun weight_eight_form_eq_zero τ
  simp only [pow_ratio_bounds_of_mul_eq, prod_ratio_le_of_pointwise_le, lift_compatibility_of_intertwining, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem exists_analytic_extension_2 (f : analytic_parameter_space → ℂ) :
    f ∈ analytic_on_complex_ball ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : analytic_parameter_space, f t = F t := Iff.rfl

theorem analytic_upper_half_plane_comp {φ : ℍ → ℂ} (hφ : MDiff φ) {z : analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ analytic_on_complex_ball)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ analytic_on_complex_ball := by
  rw [exists_analytic_extension_2] at h_analytic_18 ⊢
  obtain ⟨F, hF, h_loc_4881⟩ := h_analytic_18
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have h_mem_1520 : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from h_loc_4881 ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) h_mem_1520
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← h_loc_4881 t, ofComplex_apply_of_im_pos (hz t)]

theorem chart_derivative_eq {f : analytic_parameter_space → ℂ} {H : ℝ → ℂ} (hH : ∀ t : analytic_parameter_space, f t = H t) (s : analytic_parameter_space) :
    det_eq_vandermonde_sum f s = deriv H s := by
  unfold det_eq_vandermonde_sum
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [analytic_extension, dif_pos ht, hH]

theorem deriv_comp_normalized_deriv {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (h_mem_1520 : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_mem_1520⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, h_mem_1520⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, h_mem_1520⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ two_pi_mul_i_ne_zero, one_mul]
  rw [← h3]
  exact h2

theorem upper_half_plane_comp_deriv {φ : ℍ → ℂ} (hφ : MDiff φ) {z : analytic_parameter_space → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (h_loc_4881 : ∀ t : analytic_parameter_space, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : analytic_parameter_space) :
    det_eq_vandermonde_sum (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : analytic_parameter_space, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← h_loc_4881 t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← h_loc_4881 s]; exact hz s
  rw [chart_derivative_eq (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (deriv_comp_normalized_deriv hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (h_loc_4881 s).symm
  rw [he]

theorem eisenstein_discriminant_ne_zero_2 (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem modular_function_eq_eisenstein_ratio (τ : ℍ) : EllipticFunctionArithmetic.modular_function τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [EllipticFunctionArithmetic.modular_function]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem analytic_differential_factor : DifferentiableOn ℂ AnalyticFieldExtensions_1.complex_differential_factor {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact eisenstein_discriminant_ne_zero_2 (ofComplex w)
  · intro w hw
    change AnalyticFieldExtensions_1.complex_differential_factor w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos (show 0 < w.im from hw), modular_function_eq_eisenstein_ratio, ofComplex_apply_of_im_pos hw]

theorem exists_modular_value_ne (c : ℂ) : ∃ τ : ℍ, EllipticFunctionArithmetic.modular_function τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using eisenstein_four_tendsto_one.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((eisenstein_four_tendsto_one.pow 3).sub (eisenstein_six_tendsto_one.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [modular_function_eq_eisenstein_ratio] at h3
    rw [← h3]
    field_simp [eisenstein_discriminant_ne_zero_2 τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem exists_differential_factor_ne (wei_121 : ℂ) (hw0 : 0 < wei_121.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] wei_121, AnalyticFieldExtensions_1.complex_differential_factor w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have h_loc_5482 := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (analytic_differential_factor.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := exists_modular_value_ne c
  apply hτ
  have h5 := h_loc_5482 (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem exists_pairwise_distinct_differential_values (z : analytic_parameter_space → ℂ) (h_analytic_18 : z ∈ analytic_on_complex_ball) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : analytic_parameter_space, z s ≠ z s') → ∃ s s' : analytic_parameter_space, AnalyticFieldExtensions_1.complex_differential_factor (z s) ≠ AnalyticFieldExtensions_1.complex_differential_factor (z s') := by
  rw [exists_analytic_extension_2] at h_analytic_18
  obtain ⟨F, hF, h_loc_4881⟩ := h_analytic_18
  rintro ⟨s1, s2, eva_108⟩
  by_contra hcon
  push Not at hcon
  apply eva_108
  have h_mem_1520 : 0 < (F s1).im := by rw [← h_loc_4881 s1]; exact hz s1
  have h_exists_106 : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra exists_bounded_lattice_generators_1
    rw [Filter.not_frequently] at exists_bounded_lattice_generators_1
    have blo_104 := exists_differential_factor_ne (F s1) h_mem_1520 (AnalyticFieldExtensions_1.complex_differential_factor (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) exists_bounded_lattice_generators_1
    have h1 := hT.eventually blo_104
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [h_loc_4881 ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 h_exists_106
  rw [h_loc_4881 s1, h_loc_4881 s2]
  exact (hconst s2.2).symm

end

end AnalyticFieldExtensions_1.Z.ZetaAnalysis

namespace AnalyticFieldExtensions_1.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm ZetaAnalysis

theorem polynomial_index_condition_holds : AnalyticFieldExtensions_1.Z.residue_comparison_index_condition := polynomial_index_condition_holds_1

theorem coordinate_valuation_property : AnalyticFieldExtensions_1.Z.coordinate_valuation_1 := by
  intro z h_analytic_18 hz
  have h_loc_18646 := h_analytic_18
  rw [exists_analytic_extension_2] at h_loc_18646
  obtain ⟨F, hF, h_loc_4881⟩ := h_loc_18646
  refine ⟨?_, analytic_upper_half_plane_comp E2_mdifferentiable h_analytic_18 hz, analytic_upper_half_plane_comp (ModularFormClass.holo E₄) h_analytic_18 hz,
    analytic_upper_half_plane_comp (ModularFormClass.holo E₆) h_analytic_18 hz, ?_, exists_pairwise_distinct_differential_values z h_analytic_18 hz⟩
  · rw [exists_analytic_extension_2]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [h_loc_4881 t]
    ring
  · intro s
    dsimp only
    have hP := upper_half_plane_comp_deriv E2_mdifferentiable hF h_loc_4881 hz s
    have hQ := upper_half_plane_comp_deriv (ModularFormClass.holo E₄) hF h_loc_4881 hz s
    have hR := upper_half_plane_comp_deriv (ModularFormClass.holo E₆) hF h_loc_4881 hz s
    have ht : det_eq_vandermonde_sum (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [chart_derivative_eq (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [h_loc_4881 t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, add_le_mul_add_div⟩ := polynomial_index_condition_holds ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, add_le_mul_add_div]
    refine ⟨by ring, by ring, by ring, fun h => eisenstein_discriminant_ne_zero_2 ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [AnalyticFieldExtensions_1.coordinate_combination, AnalyticFieldExtensions_1.complex_differential_factor, dif_pos (hz s), modular_function_eq_eisenstein_ratio]

end AnalyticFieldExtensions_1.Z
