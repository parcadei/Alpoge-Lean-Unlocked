module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.FgAdjoinAndIsTranscendenceBasis_M82163
public import P.DenMulMatrixEqOne_M29024

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.local_number_field_valuation_condition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 com_125.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem sum_sq_errors_le_two {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (exc_101 : 0 ≤ t) (h_loc_18777 : t ≤ τ)
    (he : τ - t ≤ δ * μ) (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (h_loc_4980 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left h_loc_18777 hu
  have h_le_4824 : 0 ≤ u * t := mul_nonneg hu exc_101
  have h_le_4907 : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ h_le_4824 hut 2
  have hP0 : 0 ≤ P := by linarith
  have h_mem_2474 : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ prime_bound_le)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 h_mem_2474 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul h_mem_2474 huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem prime_integral_condition_sq {f : ℝ → ℝ} (hf : PrimeIntegrals_1.entries_mem_product_coordinate_model f) : PrimeIntegrals_1.entries_mem_product_coordinate_model (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem measurable_profile_difference_estimate (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (h_le_5982 : ∀ m μ, t m μ ≤ A m μ - C m μ) (h_loc_19839 : ∀ m μ, μ ∉ ima_100 p → t m μ = 0) (height_comparison_of_auxiliary_hypotheses : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : nonnegative_function_family_bound n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨mem_of_coeff_mem, ⟨bounded_presentation_embedding, hBC⟩, h_mem_1968, h_loc_13822⟩ := hC
  obtain ⟨-, ⟨mem_top_of_mem_bot, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (mem_of_coeff_mem m).add (measurable_const.mul (htm m)), ⟨bounded_presentation_embedding + mem_top_of_mem_bot, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((h_le_5982 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ ima_100 p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (h_le_5982 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [h_loc_19839 _ _ hμ, mul_zero, add_zero]
      exact h_mem_1968 m μ
  · funext μ
    simp [h_loc_13822 m hm, height_comparison_of_auxiliary_hypotheses m hm]

theorem projection_bound_of_measurable {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : nonnegative_function_family_bound n (pri_103 j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold pri_103
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold pri_103
    split_ifs
    · exact hb μ
    · simp
  · unfold pri_103
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold pri_103
    simp [show ¬ i < j by omega]

theorem measurable_bounded_of_family_bound [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator com_125.Cone.mea_101, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ ima_100 p
  · simp [com_125.mat_100, Set.indicator_of_mem hμ, hB i μ]
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

end com_125.local_number_field_valuation_condition_1
