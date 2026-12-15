module
public import P.ComplexLinearCondition_M36371
import P.PolynomialRankConditionHolds_M06244
import P.MatrixFunctionBoundHolds_M63911
import P.ContinuousMatrixSpec_M50149
import P.MatrixGroupConditionHolds_M48801

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex Filter Topology

private lemma theta_zero_characteristic {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    the_102 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M) =
      theta_phase_2 σ 0 0 z := by
  rw [theta_value_eq_phase]
  have h0 : grid_point M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [grid_point]
  simp only [h0]

theorem matrix_group_of_complex_linear (hL : matrix_group_condition_2)
    (hS : complex_linear_condition) : matrix_group_condition := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM height_ratio_le γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ height_ratio_le) γ hγ hcong τ hτ A h hθ
  have h_loc_9840 : matrix_congruence_condition_2 K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ height_ratio_le)) (hcong i j)
  have h_ne_209 : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ height_ratio_le
  have hsq := hS' γ hγ h_loc_9840 τ hτ
  have hτ' : Siegel_1 (siegel_action γ τ) := (matrix_group_condition_holds g γ hγ τ hτ).2.1
  set P := (siegel_action_denominator γ τ)⁻¹ᵀ with hP
  set d := (siegel_action_denominator γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have com_109 : ∀ z, (h z ^ 2 - d * E z) * theta_phase_2 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, theta_zero_characteristic, theta_zero_characteristic] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := polynomial_rank_condition_holds g M h_ne_209 hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => the_102 M (siegel_action γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * the_102 M τ z c₁ ^ 2 with hΦ
  have h_loc_22693 : ∀ z, Φ z * theta_phase_2 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination the_102 M τ z c₁ ^ 2 * com_109 z
  have h_cont_19 : Continuous Φ := by
    have h1 : Continuous fun w => the_102 M (siegel_action γ τ) w c₁ :=
      continuousOn_univ.mp (matrix_function_bound_holds g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => the_102 M τ w c₁ :=
      continuousOn_univ.mp (matrix_function_bound_holds g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have h_exists_106 : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), theta_phase_2 τ 0 0 z ≠ 0 := by
    by_contra eva_108
    rw [Filter.not_frequently] at eva_108
    have exi_115 : (fun z => the_102 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      eva_108.mono fun z hz => by simpa [hc₀, theta_zero_characteristic] using hz
    have house_zero_2 := (matrix_function_bound_holds g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) exi_115
    obtain ⟨z, hz⟩ := continuous_matrix_spec g M τ hτ c₀
    exact hz (house_zero_2 (Set.mem_univ z))
  have h_loc_3015 : Φ 0 = 0 := by
    by_contra eva_108
    have exi_115 : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := h_cont_19.continuousAt.eventually_ne eva_108
    obtain ⟨z, hz₁, hz₂⟩ := (h_exists_106.and_eventually exi_115).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (h_loc_22693 z)
  have h_loc_1940 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, h_loc_1940, mulVec_zero, mul_one] at h_loc_3015
  have h_loc_10947 : the_102 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * the_102 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination h_loc_3015 -
      (the_102 M (siegel_action γ τ) 0 c₁ + h 0 * the_102 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') h_loc_10947

end w_arith.AbelianHeights_1

