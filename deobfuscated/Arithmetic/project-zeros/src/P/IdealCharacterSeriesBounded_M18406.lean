import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma differentiable_inv_ideal_character_series {K : Type} [Field K] [NumberField K]
    (c : IdealCharacterData K) : Differentiable ℂ (fun s => (c.ideal_character_series s)⁻¹) := by
  have h_loc_24996 : (fun s => (c.ideal_character_series s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.real_places.card) * (Gammaℝ (s + 1))⁻¹ ^ c.real_places.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [IdealCharacterData.ideal_character_series, mul_inv, inv_pow]
  rw [h_loc_24996]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma ideal_character_series_ne_zero {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K)
    (s : ℂ) (hs : 0 < s.re) : c.ideal_character_series s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold IdealCharacterData.ideal_character_series
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem ideal_character_series_bounded_1 (hH : ideal_character_series_continuation) {K : Type} [Field K]
    [NumberField K] (c : IdealCharacterData K) (hc : ¬ c.ideal_character_condition) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.ideal_character_series_1 s‖ ≤ B := by
  obtain ⟨⟨ξ, h_diff_10, hξ, h_arg_2783⟩, -⟩ := hH K c
  obtain ⟨h_loc_13027, -⟩ := h_arg_2783 hc
  set g : ℂ → ℂ := fun s => (c.ideal_character_series s)⁻¹ with h_arg_10410
  have hgd : Differentiable ℂ g := differentiable_inv_ideal_character_series c
  set h : ℂ → ℂ := fun s => ξ s * g s with h_loc_9194
  have h_le_545 : Differentiable ℂ h := h_diff_10.mul hgd
  have h_le_3732 : h 1 = 0 := by simp [h_loc_9194, h_loc_13027]
  set u : ℂ → ℂ := dslope h 1 with h_arg_6372
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_le_545.differentiableOn
  have h_loc_24123 : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero h_le_3732 s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.ideal_character_series_1 s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.ideal_character_series s * g s = 1 :=
      mul_inv_cancel₀ (ideal_character_series_ne_zero c s (by linarith))
    have key : (s - 1) * (s * c.ideal_character_series_1 s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.ideal_character_series_1 s)
          = s * (s - 1) * c.ideal_character_series_1 s * (c.ideal_character_series s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (h_loc_24123 s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 det_eq_weight_two_minor => ?_⟩
  have twisted_real_part_cosine_bound : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, det_eq_weight_two_minor⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s twisted_real_part_cosine_bound
  have hnorm : ‖(s : ℂ)‖ * ‖c.ideal_character_series_1 s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have h_loc_12121 : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [h_loc_12121] at hnorm
  have h0 : 0 ≤ ‖c.ideal_character_series_1 s‖ := norm_nonneg _
  nlinarith

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
