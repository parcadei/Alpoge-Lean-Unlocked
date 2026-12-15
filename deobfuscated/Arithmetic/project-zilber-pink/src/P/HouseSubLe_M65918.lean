module
public import P.DistLeOfRareResidueError_M33057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisGroup

theorem house_sub_le_3 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  refine (NumberField.house_add_le _ _).trans ?_
  have h2 := NumberField.house_mul_le ((-1 : ℤ) : L) b
  rw [NumberField.house_intCast] at h2
  norm_num at h2
  linarith

theorem house_minor_le {g g' : Matrix (Fin 2) (Fin 2) (𝓞 L)} {H : ℝ}
    (hg : ∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ H) (hg' : ∀ i j, NumberField.house ((g' i j : 𝓞 L) : L) ≤ H) :
    NumberField.house (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) ≤ 2 * H ^ 2 := by
  have e : (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) =
      ((g 0 0 : 𝓞 L) : L) * ((g' 0 1 : 𝓞 L) : L) - ((g 0 1 : 𝓞 L) : L) * ((g' 0 0 : 𝓞 L) : L) := by
    push_cast; ring
  rw [e]
  refine (house_sub_le_3 _ _).trans ?_
  have m1 := NumberField.house_mul_le ((g 0 0 : 𝓞 L) : L) ((g' 0 1 : 𝓞 L) : L)
  have dot_product_singleton_words := NumberField.house_mul_le ((g 0 1 : 𝓞 L) : L) ((g' 0 0 : 𝓞 L) : L)
  have n1 := NumberField.house_nonneg ((g 0 0 : 𝓞 L) : L)
  have power_growth_estimate_of_le_pow := NumberField.house_nonneg ((g 0 1 : 𝓞 L) : L)
  have p1 : NumberField.house ((g 0 0 : 𝓞 L) : L) * NumberField.house ((g' 0 1 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 0) (hg' 0 1) (NumberField.house_nonneg _) (n1.trans (hg 0 0))
  have p2 : NumberField.house ((g 0 1 : 𝓞 L) : L) * NumberField.house ((g' 0 0 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 1) (hg' 0 0) (NumberField.house_nonneg _) (power_growth_estimate_of_le_pow.trans (hg 0 1))
  nlinarith

theorem interval_scale_product_le {c k t ρ₀ h_loc_7156 Hn : ℝ} {h_loc_15102 : ℕ} (hc : 0 ≤ c) (hk : 1 ≤ k) (ht : 1 ≤ t) (h_le_1312 : 1 ≤ ρ₀)
    (h_loc_7275 : 0 ≤ h_loc_7156) (h_le_6175 : 1 ≤ Hn) (hlo : t * ρ₀ + 2 ≤ h_loc_15102) (hhi : (h_loc_15102 : ℝ) ≤ 2 * t * (ρ₀ + 1)) :
    c * (k * h_loc_15102) ^ 2 * Real.log (2 * Hn) + c * k * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102) ≤
      4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
        c * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_lt_718 : 1 ≤ t * ρ₀ := one_le_mul_of_one_le_of_one_le ht h_le_1312
  have h_loc_3766 : (1 : ℝ) ≤ h_loc_15102 := by linarith
  have h_loc_15566 : k * (h_loc_15102 : ℝ) ≤ 2 * (k * t * (ρ₀ + 1)) := by
    have := mul_le_mul_of_nonneg_left hhi matrix_comparison_of_local_data.le
    linarith
  have hL : 0 ≤ Real.log (2 * Hn) := Real.log_nonneg (by linarith)
  have hsq : (k * (h_loc_15102 : ℝ)) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
    have h0 : 0 ≤ k * (h_loc_15102 : ℝ) := by positivity
    calc (k * (h_loc_15102 : ℝ)) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_loc_15566 2
      _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
  have h2 : c * (k * h_loc_15102) ^ 2 * Real.log (2 * Hn) ≤ 4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) hL
    linarith
  have hpos : (0 : ℝ) < 24 * k * h_loc_15102 := by positivity
  have h_loc_12726 : Real.log (24 * k * h_loc_15102) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
    Real.log_le_log hpos (by linarith)
  have hle_124 : 0 ≤ Real.log (24 * k * h_loc_15102) := Real.log_nonneg (by nlinarith)
  have hb : k * (t * h_loc_7156 + 4 * h_loc_15102) ≤ k * t * (h_loc_7156 + 8 * (ρ₀ + 1)) := by linarith
  have h3 : c * k * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102) ≤
      c * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    have ha : 0 ≤ k * (t * h_loc_7156 + 4 * h_loc_15102) := by positivity
    calc c * k * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102)
        = c * ((k * (t * h_loc_7156 + 4 * h_loc_15102)) * Real.log (24 * k * h_loc_15102)) := by ring
      _ ≤ c * ((k * t * (h_loc_7156 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb h_loc_12726 hle_124 (by positivity)) hc
      _ = _ := by ring
  linarith

theorem scale_ratio_le_tenth {S δ Λ a X d : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < a) (ha : a ≤ S) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ S) (hX : X ≤ 5 * S ^ 4) :
    d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_3439 : 1 ≤ δ * S := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have h1 : d * (2 * a * X) * (12 * a) ≤ 120 * S ^ 7 := by
    have e : d * (2 * a * X) * (12 * a) = 24 * (d * a ^ 2) * X := by ring
    rw [e]
    have hda : d * a ^ 2 ≤ S * S ^ 2 := mul_le_mul hd (pow_le_pow_left₀ ha0.le ha 2) (by positivity) hS0.le
    have h_le_1247 : 0 ≤ d * a ^ 2 := by positivity
    calc 24 * (d * a ^ 2) * X ≤ 24 * (d * a ^ 2) * (5 * S ^ 4) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 24 * (S * S ^ 2) * (5 * S ^ 4) := by gcongr
      _ = 120 * S ^ 7 := by ring
  have h2 : 120 * S ^ 7 ≤ δ ^ 3 * Λ := by
    have h3 : 1 ≤ (δ * S) ^ 3 := one_le_pow₀ h_le_3439
    have hlo_156 : S ^ 2 ≤ S ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : 120 * S ^ 7 ≤ S ^ 17 := by
      have e : S ^ 17 = S ^ 10 * S ^ 7 := by ring
      have h7 : 0 < S ^ 7 := pow_pos hS0 7
      have : 120 ≤ S ^ 10 := by nlinarith
      rw [e]
      nlinarith
    calc 120 * S ^ 7 ≤ S ^ 17 := h4
      _ ≤ (δ * S) ^ 3 * S ^ 17 := le_mul_of_one_le_left (by positivity) h3
      _ = δ ^ 3 * S ^ 20 := by ring
      _ ≤ δ ^ 3 * Λ := by gcongr
  have key : d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) = d * (2 * a * X) * (12 * a) / (3 * (δ ^ 2 * Λ)) := by
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by norm_num)]
  have e : δ * (3 * (δ ^ 2 * Λ)) = 3 * (δ ^ 3 * Λ) := by ring
  rw [e]
  linarith

end GaloisGroup

end com_125.Field.Quantitative_1
