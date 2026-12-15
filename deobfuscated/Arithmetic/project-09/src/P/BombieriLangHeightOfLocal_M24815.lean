import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace w_arith.Hyperbolic_1

private lemma exists_continuous_linear_dual_coordinates {N k : ℕ} (B : Fin k → Space_1 N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : Space_1 N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma ext_of_eq_on_coordinates {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : Space_1 n →L[ℂ] M} (h : ∀ j, f (drop_nonpos_of_zero_direction j) = g (drop_nonpos_of_zero_direction j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [drop_nonpos_of_zero_direction] using h j

private lemma normalized_point_condition {N : ℕ} (ℓ : Space_1 N →L[ℂ] ℂ) (k : Space_1 N → ℝ)
    (y₀ : Space_1 N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (house_zero_2 : ∀ z, r < dist z y₀ → k z = 0) :
    field_point_condition fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have h_loc_7254 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, h_loc_7254]
      filter_upwards [h1, h2] with z coordinate_height_bound_one hz2
      apply house_zero_2
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have h_loc_15676 : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem bombieri_lang_height_of_local : bombieri_lang_height_hypothesis := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := exists_continuous_linear_dual_coordinates _ hB
  set h_loc_25200 := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : Space_1 N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : Space_1 N →L[ℂ] Space_1 n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have h_loc_5784 : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [first_jet_vectors] at this
    simp [ℓ, y₀, this]
  have h_loc_22365 : L y₀ = 0 := by
    have := hΛ 0
    simp [first_jet_vectors] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have h_loc_16959 : ℓ.comp h_loc_25200 = 0 := by
    refine ext_of_eq_on_coordinates fun j => ?_
    have := hΛ j.succ
    simp [first_jet_vectors] at this
    simp [ℓ, h_loc_25200, this, (Fin.succ_ne_zero j).symm]
  have h_le_986 : L.comp h_loc_25200 = ContinuousLinearMap.id ℂ _ := by
    refine ext_of_eq_on_coordinates fun j => ?_
    have := hΛ j.succ
    simp [first_jet_vectors, drop_nonpos_of_zero_direction] at this
    ext i
    simp [L, h_loc_25200, drop_nonpos_of_zero_direction, this, Pi.single_apply]
  have h_loc_9567 : HasFDerivAt χ h_loc_25200 t₀ := hχ.differentiableAt.hasFDerivAt
  set G : Space_1 n → Space_1 n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have hco_100 : ContDiffAt ℂ ω G t₀ := by
    have h_loc_7550 : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ h_loc_7550).inv (by simpa [y₀] using h_loc_5784.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ h_loc_7550)
  have h_loc_19712 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (Space_1 n) : Space_1 n →L[ℂ] Space_1 n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp h_loc_25200) t₀ := ℓ.hasFDerivAt.comp t₀ h_loc_9567
    have h_loc_21736 := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, h_loc_5784])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp h_loc_25200) t₀ := L.hasFDerivAt.comp t₀ h_loc_9567
    refine (h_loc_21736.smul h2).congr_fderiv ?_
    rw [h_loc_16959, h_le_986]
    simp [← hy₀, h_loc_5784, h_loc_22365]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := hco_100.localInverse h_loc_19712 hn
  have h_loc_1738 : ContDiffAt ℂ ω H (G t₀) := hco_100.to_localInverse h_loc_19712 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (hco_100.hasStrictFDerivAt' h_loc_19712 hn).eventually_left_inverse
  have h_loc_19382 : G t₀ = L y₀ := by simp [G, ← hy₀, h_loc_5784]
  have h_loc_1191 : H (G t₀) = t₀ := hleft.self_of_nhds
  have eval2_smul_of_is_homogeneous : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have h_le_7039 : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [h_loc_19382]; exact L.continuous.tendsto y₀
    have h_loc_19150 : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [h_loc_1191] using h_loc_1738.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := h_le_7039.eventually (h_loc_1738.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := h_le_7039.eventually (h_loc_19150.eventually hψ)
    filter_upwards [e1, e2] with z coordinate_height_bound_one hz2
    exact hz2.comp z (((coordinate_height_bound_one.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp eval2_smul_of_is_homogeneous
  have h_lt_180 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at h_loc_5784
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have h_lt_112 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have h_mem_134 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : Space_1 N → ℝ := fun z => β z * ψ (H (L z))
  have house_zero_2 : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact house_zero_2 w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), normalized_point_condition ℓ k y₀ ρ hk (by linarith) house_zero_2, ?_⟩
  have h_loc_7550 := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp h_loc_7550).inv₀ (by simp [← hy₀, h_loc_5784])).smul h_loc_7550
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, h_loc_5784] using hpc.tendsto
  have combine_arithmetic_bounds : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    exists_ad_nilpotent_eigenvector_of_row_pairings.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [combine_arithmetic_bounds, hleft] with t mem_base_of_mem_dvr_localizations height_pair_one
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall mem_base_of_mem_dvr_localizations, hL, height_pair_one, one_mul]

end w_arith.Hyperbolic_1
