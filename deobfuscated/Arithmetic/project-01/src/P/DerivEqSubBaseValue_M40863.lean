import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.WeierstrassDedekindValuationCondition_M52144

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J.ModularFunctionAnalysis

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem differentiable_on_eisenstein_four : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) matrix_point_compatibility :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem differentiable_on_discriminant : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) matrix_point_compatibility :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem differentiable_on_complex_factor : DifferentiableOn ℂ complex_differential_factor matrix_point_compatibility :=
  (differentiable_on_eisenstein_four.pow 3).div differentiable_on_discriminant (fun _ _ => discriminant_ne_zero _)

theorem modular_function_and_discriminant_smul (γ : SL(2, ℤ)) (τ : ℍ) : modular_function (γ • τ) = modular_function τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have eva_108 : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold modular_function
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem padic_lift_of_norm_bound (frame_residual : ℝ) (hy0 : 0 < frame_residual) : ∃ C : ℝ, ∀ τ : ℍ, frame_residual ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with h_loc_13165
  have h_diff_80 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * frame_residual) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * frame_residual < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨h_diff_80.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with h_arg_1052
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [h_arg_1052, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have exists_bounded_automorphy_factor_1 : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, exists_bounded_automorphy_factor_1, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem weighted_filtration_transfer (q : ℂ) (hq : q ≠ 0) : EllipticFunctionArithmetic.P.finite_point_modification q = G q := by
  simp only [EllipticFunctionArithmetic.P.finite_point_modification, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem eisenstein_cusp_value : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.eisenstein_four_tendsto_one_1.limUnder_eq

theorem analytic_at_parametric_map : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [eisenstein_cusp_value]; norm_num)

theorem period_function_space : G 0 = 0 := by
  simp only [G, eisenstein_cusp_value, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem finite_point_modification_zero : EllipticFunctionArithmetic.P.finite_point_modification 0 = 0 := by
  have h1 : EllipticFunctionArithmetic.P.finite_point_modification 0 = limUnder (𝓝[≠] (0 : ℂ)) EllipticFunctionArithmetic.P.finite_point_modification :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := analytic_at_parametric_map.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [period_function_space] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (weighted_filtration_transfer q hq).symm)

theorem finite_point_modification_eq : EllipticFunctionArithmetic.P.finite_point_modification = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, finite_point_modification_zero, period_function_space]
  · exact weighted_filtration_transfer q hq

theorem analytic_at_modification_zero : AnalyticAt ℂ EllipticFunctionArithmetic.P.finite_point_modification 0 := by
  rw [finite_point_modification_eq]
  exact analytic_at_parametric_map

end

end EllipticFunctionArithmetic.J.ModularFunctionAnalysis

namespace EllipticFunctionArithmetic.J.ModularFunctionAnalysis

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem eventually_norm_eisenstein_four_ge_half : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.eisenstein_four_tendsto_one_1.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem chart_comparison_of_graded_generators : ∃ pol_105 C : ℝ, ∀ z : ℂ, pol_105 ≤ z.im →
    complex_differential_factor z * EllipticFunctionArithmetic.P.finite_point_modification (eval_product_coeff_relation z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖complex_differential_factor z‖ := by
  obtain ⟨A, hA⟩ := eventually_norm_eisenstein_four_ge_half
  obtain ⟨C1, integral_finset⟩ := padic_lift_of_norm_bound 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have coordinate_height_bound_one : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have h_loc_20889 : τ.im = z.im := rfl
  have h_loc_8782 : complex_differential_factor z = modular_function τ := by
    unfold complex_differential_factor
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have h_ne_zero_894 : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : eval_product_coeff_relation z = Function.Periodic.qParam 1 (τ : ℂ) := EllipticFunctionArithmetic.eval_product_eq_q_param z
  have hh : EllipticFunctionArithmetic.P.finite_point_modification (eval_product_coeff_relation z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, weighted_filtration_transfer _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h_loc_8782, hh]
    unfold modular_function
    field_simp
  · rw [h_loc_8782]
    have hD := integral_finset τ (by rw [h_loc_20889]; exact coordinate_height_bound_one)
    rw [h_loc_20889] at hD
    have hlt_101 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.exp_pos (-2 * Real.pi * z.im)
    have h_lt_602 : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have specialize_rename_eq_aeval : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖modular_function τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold modular_function
      rw [norm_div, norm_pow]
    have h_lt_18 := Real.exp_pos (2 * Real.pi * z.im)
    have hlo_102 : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖modular_function τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) hlt_101]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD h_lt_18.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have exh_100 := Real.log_le_log (by positivity) hlo_102
    rw [Real.log_div h_lt_18.ne' (by positivity), Real.log_exp] at exh_100
    linarith

theorem deriv_eq_sub_base_value : EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 := by
  intro c
  obtain ⟨τ, hτ⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_discrete_condition c
  refine ⟨τ, ?_⟩
  unfold modular_function
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end EllipticFunctionArithmetic.J.ModularFunctionAnalysis

namespace EllipticFunctionArithmetic.J

theorem elliptic_complex_sequence_estimate : EllipticFunctionArithmetic.P.complex_sequence_estimate :=
  ⟨⟨ModularFunctionAnalysis.differentiable_on_complex_factor, ModularFunctionAnalysis.differentiable_on_discriminant⟩, ModularFunctionAnalysis.modular_function_and_discriminant_smul, ModularFunctionAnalysis.padic_lift_of_norm_bound,
    ModularFunctionAnalysis.analytic_at_modification_zero, ModularFunctionAnalysis.finite_point_modification_zero, ModularFunctionAnalysis.chart_comparison_of_graded_generators⟩

theorem mutual_dependence_and_separation : EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 := ModularFunctionAnalysis.deriv_eq_sub_base_value

end EllipticFunctionArithmetic.J
