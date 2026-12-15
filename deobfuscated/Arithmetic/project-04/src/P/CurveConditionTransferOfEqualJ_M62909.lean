module
public import P.IsScalarMatrix_M39924
import P.ExistsRingEquivOverCountable_M91246
import P.ExistsScaledPeriodPair_M58944

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma exists_common_weighted_scaling {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have abv_100 : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have h_lt_1240 : e₄ = 0 := by  simpa [h4, abv_100] using hK
    have h_le_3914 : e₆ ≠ 0 := by  rintro rfl; simp [h_lt_1240] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact abv_100 (by simpa [h_le_3914] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, h_lt_1240], ?_⟩
    rw [hμ]; field_simp
  by_cases abv_100 : c₆ = 0
  · have h_le_3914 : e₆ = 0 := by simpa [h4, abv_100] using hK.symm
    have h_lt_1240 : e₄ ≠ 0 := by rintro rfl; simp [h_le_3914] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [h_lt_1240] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [abv_100, h_le_3914]⟩
    rw [hμ]; field_simp
  have h_lt_1240 : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [abv_100] using hK.symm
    have h_le_3914 : e₆ = 0 := by simpa [h4] using this
    simp [h_le_3914] at he
  have h_le_3914 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [h_lt_1240, abv_100] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have h_loc_5653 : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero abv_100 h_lt_1240) (mul_ne_zero h_le_3914 h4) (by simpa using hν.symm)
  refine ⟨ν, h_loc_5653, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem curve_condition_transfer_of_equal_j {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv_1 V) = jInv_1 W) (h : weierstrass_curve_condition_1 W) : weierstrass_curve_condition_1 V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := exists_ring_equiv_over_countable (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with h_arg_5288
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have h_ne_zero_79 : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have h_ne_zero_249 : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have h_loc_8782 : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [jInv_1, map_div₀, map_pow, hτ] at this
    exact this.symm
  have h_loc_11005 := congrArg σ V.c_relation
  have h_loc_1937 := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h_loc_11005 h_loc_1937
  have h_mem_256 : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply h_ne_zero_79; linear_combination h_loc_11005 / 1728 + h0 / 1728
  have h_loc_17032 : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply h_ne_zero_249; linear_combination h_loc_1937 / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff h_ne_zero_249 h_ne_zero_79] at h_loc_8782
    linear_combination 1728 * h_loc_8782 - τ W.c₄ ^ 3 * h_loc_11005 + σ V.c₄ ^ 3 * h_loc_1937
  obtain ⟨μ, hμ0, h4, abv_100⟩ := exists_common_weighted_scaling h_loc_17032 h_mem_256 hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_scaled_period_pair L hμ0
  have hPL : is_period_pair (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, abv_100]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end Corollaries_1.SubspaceDegree
