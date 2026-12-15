module
public import P.ErrorBoundTransform_M77087
public import P.FundamentalIntervalProfileBound_M46695
public import P.ScaleProfileNonneg_M29798
public import P.ProfileBoundOfMeasurableBounded_M69371
public import P.UltrafilterExtensionScaleBound_M43591

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def scale_profile (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem log_scale_growth_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    UltrafilterScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    EncodingSizeBounds ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile η (μ / l)).toNNReal)
      (fun _ => q) (l * L ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := FlatUltrafilterModel.ultrafilter_extension_scale_bound c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω S G L l η q q₁ _ _ U hreg hL special_linear hPL hLc h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212 h_le_7100 hl hP h_loc_15316 h_le_1947 hq₁
    h_loc_6669 dedekind_valuation h_loc_20672 h
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have coefficient_norm_4 : (1 : ℝ) ≤ L := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_le_7854 : 10000 * L ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_loc_17299 : L ≤ S := by nlinarith
  have h_le_87 : L ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ coefficient_norm_4 (by omega)) hLc
  have h_loc_3254 : (1 : ℝ) ≤ L ^ c₁ := one_le_pow₀ coefficient_norm_4
  have h_le_8816 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_loc_7240
  have h_loc_23704 : 2 * S ^ 30 ≤ l := by
    have h_le_6153 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := h_loc_7240
  have h_loc_14645 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have hlo_172 : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [h_loc_14645]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h_mem_1198 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := h_le_1947 P hP'
    have h_le_6587 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 h_le_6587
      _ ≤ q₁ := hlo_172
  obtain ⟨f, hfm, hfb, hf, h_loc_10457⟩ := hc₁ w ω S G L l η q₁ U hreg hL special_linear hPL h_le_87 h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212
    h_le_7100 hl hP h_mem_1198 h_loc_6669 dedekind_valuation h_loc_20672 h
  have h_mem_2507 : 1 / η ≤ S := h_le_7100.trans h_loc_17299
  have exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_loc_17299
  have h_loc_18101 : EncodingSizeBounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_arg_11980, fun P hP' => ?_⟩
    have := h_mem_1198 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_6587 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have exc_100 : l ^ 2 ≤ G := h_loc_18329
  have hlo_200 : (0 : ℝ) ≤ l := by linarith
  have h_mem_1551 : l * L ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_le_87 hlo_200
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 hlo_200
  have hB : l * L ^ c₁ ≤ G := by nlinarith
  have hB' : l * L ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_le_2234 : L ≤ L ^ 2 := by nlinarith
  have h_le_7780 : 702 * L ≤ S := by linarith [h_le_7854, h_le_2234, sq_nonneg L]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_loc_14054 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have lie_bracket_eq_zero_of_ne : 700 / S + 2 / S ≤ 1 := by rw [h_loc_14054, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_loc_14054]
    have h1 : 1 / η * (702 / S) ≤ L * (702 / S) := by
      apply mul_le_mul_of_nonneg_right h_le_7100; positivity
    have h2 : L * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := FlatUltrafilterModel.galois_modulus_comparison (l := l) hreg hη h_le_7212 h_mem_2507 exh_100 h_loc_15316 h_loc_18101 hlo_172 hfm hfb hf hB hB' he lie_bracket_eq_zero_of_ne hce
    h_loc_10457
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile_1 η (μ / l)).toNNReal := rfl
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
    have h_loc_24386 : (0 : ℝ) ≤ l * L ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * L ^ c₁ := le_trans h_loc_23704 (le_mul_of_one_le_right hlo_200 h_loc_3254)
    have h2 : l * L ^ c₁ * 2 ≤ l * L ^ c₁ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 h_loc_24386
    have h3 : l * L ^ c₁ + 2 * S ^ 30 ≤ l * L ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * L ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * L ^ (c₁ + 2)) := by gcongr
      _ = l * L ^ (c₁ + 2) / η := by ring
  · have hlt_103 : 0 < η := hη
    have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end com_125
