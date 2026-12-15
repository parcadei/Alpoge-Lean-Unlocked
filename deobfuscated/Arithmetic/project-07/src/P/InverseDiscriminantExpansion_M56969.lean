module
public import P.HasModularExpansion_M72242
public import P.DiscriminantCoeffIsInteger_M33357

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def analytic_matrix_value (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma reciprocal_discriminant_product (τ : ℍ) : analytic_matrix_value τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [analytic_matrix_value, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma normalized_discriminant_tendsto_one : Tendsto analytic_matrix_value atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (reciprocal_discriminant_product τ).symm

private lemma normalized_discriminant_periodic (τ : ℍ) : analytic_matrix_value ((1 : ℝ) +ᵥ τ) = analytic_matrix_value τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [analytic_matrix_value, hq, hΔ]

private lemma normalized_discriminant_mdifferentiable : MDiff analytic_matrix_value := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma analytic_discriminant_cusp_at_zero : AnalyticAt ℂ (cuspFunction 1 analytic_matrix_value) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex normalized_discriminant_periodic) normalized_discriminant_mdifferentiable
    (normalized_discriminant_tendsto_one.isBigO_one ℝ)

private lemma has_sum_reciprocal_q_expansion (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 analytic_matrix_value).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (analytic_matrix_value τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex normalized_discriminant_periodic) normalized_discriminant_mdifferentiable
    (normalized_discriminant_tendsto_one.isBigO_one ℝ) τ

private lemma analytic_at_cusp_discriminant : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma reciprocal_mul_discriminant_eq_x :
    qExpansion 1 analytic_matrix_value * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul analytic_discriminant_cusp_at_zero
    analytic_at_cusp_discriminant]
  have han : AnalyticAt ℂ (cuspFunction 1 (analytic_matrix_value * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analytic_discriminant_cusp_at_zero.continuousAt
      analytic_at_cusp_discriminant.continuousAt]
    exact analytic_discriminant_cusp_at_zero.mul analytic_at_cusp_discriminant
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((analytic_matrix_value * discriminant) τ) := by
    intro τ
    have com_102 : (analytic_matrix_value * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, analytic_matrix_value]
      field_simp [discriminant_ne_zero τ]
    rw [com_102]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (analytic_matrix_value * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (analytic_matrix_value * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma discriminant_constant_coeff_zero : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos analytic_at_cusp_discriminant
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma exists_integral_reciprocal_expansion : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (analytic_matrix_value τ) := by
  choose derivation_eq_on_transcendence_basis h_lt_573 using discriminant_coeff_is_integer
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ derivation_eq_on_transcendence_basis (n + 1) with hD
  have exists_normalized_moment_derivative : derivation_eq_on_transcendence_basis 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [h_lt_573] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, exists_normalized_moment_derivative]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_loc_21149 : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [discriminant_constant_coeff_zero]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, h_lt_573]
  have hA : qExpansion 1 analytic_matrix_value = φ e := by
    have h1 := reciprocal_mul_discriminant_eq_x
    rw [h_loc_21149] at h1
    have h_loc_21736 : qExpansion 1 analytic_matrix_value * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have h_ne_zero_238 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, exists_normalized_moment_derivative] at this
    exact mul_right_cancel₀ h_ne_zero_238 (h_loc_21736.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using has_sum_reciprocal_q_expansion τ

private lemma q_param_pow_eq_exp (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem inverse_discriminant_expansion (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      has_modular_expansion p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := exists_integral_reciprocal_expansion
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := q_param_pow_eq_exp p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, analytic_matrix_value, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end Corollaries_1
