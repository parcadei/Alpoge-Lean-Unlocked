module
public import P.InvariantPairApproximation_M30483

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def parameter_size_condition (ω : indexed_polynomial_family_parameter_condition) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.complex_realization_condition Y ζ ∧ w.GeneratedFunctionAlgebra ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.extension_set_of_finset ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.extension_set_of_finset * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.extension_set_of_finset * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.pow_100 P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.pow_100 P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.pow_100 P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem parameter_size_condition.mono {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.parameter_size_condition ω Y ζ) :
    w.parameter_size_condition ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_loc_6245, hP⟩ := h
  refine ⟨fun P h_loc_14536 => ⟨(hT P h_loc_14536).1, (hT P h_loc_14536).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_loc_6245,
    fun P h_loc_14536 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨eva_108, u, hu, h1, h2⟩ := hP P h_loc_14536
    exact ⟨eva_108, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem parameter_size_condition.card_le_pow_of_binary_map_height_bound {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ} (h : w.parameter_size_condition ω Y ζ) : ω.complex_realization_condition Y ζ := h.1

theorem parameter_size_condition.generated_algebra_of_ideal_bounds {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ} (h : w.parameter_size_condition ω Y ζ) : w.GeneratedFunctionAlgebra ω := h.2.1

def finite_ball_scale_bound (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ) : Prop :=
  AdmissibleScale c sc g T' ∧ w.parameter_size_condition sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.extension_set_of_finset ^ 10 ≤ T'

def ball_scale_condition (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) : Prop := FiniteMeasureScaleBounds c sc g ∧ w.finite_ball_scale_bound c sc g sc.T

theorem finite_ball_scale_bound.finite_ball_condition_of_le {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T' : ℝ} (hW : w.finite_ball_scale_bound c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.finite_ball_scale_bound c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩, h_loc_22099, extension_size_le⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_mem_2083 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ h_mem_2083 hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, abv_100, fun P hP => ?_, h_loc_9582⟩, parameter_size_condition.mono w hinv h_loc_22099, extension_size_le⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
