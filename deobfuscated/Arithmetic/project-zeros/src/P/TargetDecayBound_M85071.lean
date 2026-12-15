module

public import P.WeightedGroupProfile_M39422
public import P.TargetNonnegAndLe_M01200
public import P.IntegralAbsWeightedProfileLe_M71877
public import P.VariationSubLe_M78253
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem measurable_weighted_group_profile {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_829 : 0 < Δ) (h_loc_7337 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    Measurable (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) ∧
      (∀ u, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4) ∧
      ∫ u in (0 : ℝ)..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
        8 * (1 + |γ|) * Δ * (1 + integral_cutoff u0 T) ∧
      BoundedVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T) ∧
      (eVariationOn (fun u => weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 T)).toReal ≤ 20 * (1 + |γ|) * (1 + integral_cutoff u0 T) := by
  have hT : 0 ≤ T := le_trans (by positivity) hRT
  have h_loc_19033 : 0 < u0 := by linarith
  have hM : 0 ≤ integral_cutoff u0 T :=
    mul_nonneg h_loc_19033.le (Real.log_nonneg (by have := div_nonneg hT h_loc_19033.le; linarith))
  have hV := FiniteMeasureBound.weighted_group_profile_variation (γ := γ) hψ hu0 h_ne_zero_829 h_loc_7337 hRT hTR τ
  refine ⟨(FieldExtensionMeasures.weighted_group_profile_measurable γ ψ u0 T Δ R τ).sub
      (FieldExtensionMeasures.measurable_target γ ψ u0 T τ), fun u => ?_,
    IntegrableSum.integral_abs_weighted_profile_le (γ := γ) hψ hu0 h_ne_zero_829 h_loc_7337 hRT hTR τ,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hV⟩
  obtain ⟨h1, h2⟩ := FieldExtensionMeasures.weighted_group_profile_bounds (γ := γ) hψ h_loc_19033 T h_ne_zero_829 R τ u
  obtain ⟨h3, -, h4⟩ := FieldExtensionMeasures.target_nonneg_and_le (γ := γ) hψ h_loc_19033 T τ u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem target_decay_bound {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T : ℝ} (hu0 : 0 < u0)
    (hT : 0 ≤ T) (τ : G) :
    Measurable (target γ ψ u0 T τ) ∧
      (∀ u, 0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0))) ∧
      (∀ u, u ∉ Set.Icc 0 T → target γ ψ u0 T τ u = 0) ∧
      ∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u ≤ 2 * integral_cutoff u0 T := by
  refine ⟨FieldExtensionMeasures.measurable_target γ ψ u0 T τ, fun u => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := FieldExtensionMeasures.target_nonneg_and_le (γ := γ) hψ hu0 T τ u
    exact ⟨h1, h2⟩
  · unfold target
    exact if_neg hu
  · have hcont : ContinuousOn (fun u : ℝ => 2 * (u0 / (u0 + u))) (Set.uIcc 0 T) := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have : u0 + u ≠ 0 := by linarith [hu.1]
      fun_prop (disch := assumption)
    have hmono : (∫ u in (0 : ℝ)..T, target γ ψ u0 T τ u) ≤
        ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) :=
      intervalIntegral.integral_mono_on hT
        (FieldExtensionMeasures.target_interval_integrable (γ := γ) hψ hu0 T τ 0 T) hcont.intervalIntegrable
        fun u hu => by
          have := (FieldExtensionMeasures.target_nonneg_and_le (γ := γ) hψ hu0 T τ u).2.1
          rwa [max_eq_left hu.1] at this
    have h_loc_14243 : ∫ u in (0 : ℝ)..T, 2 * (u0 / (u0 + u)) = 2 * integral_cutoff u0 T := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0, add_zero,
        integral_inv_of_pos hu0 (by linarith)]
      unfold integral_cutoff
      congr 2
      field_simp
    linarith

end ExtendedRiemannHypothesis_1.IntegrableSums
