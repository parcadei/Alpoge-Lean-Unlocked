module
public import P.LogWindowWeightEqZero_M24022
public import P.IndicatorTransformEqMovedEval_M38100
public import P.IntegrableIndicatorInvIcc_M96760

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125
namespace LogarithmicIntegral_1

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem log_scale_index_mul_le (hh : 0 < h₀) : (log_scale_index (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold log_scale_index
  linarith

theorem log_interval_term_mem_unit (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : log_interval_term e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold log_interval_term
  split_ifs
  · exact log_window_weight_mem_unit_interval he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem exists_log_grid_index (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (weight_difference_bound : j₂ + log_scale_index (1 / 20) h₀ < j₃ - log_scale_index (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - log_scale_index (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + log_scale_index (1 / 20) h₀ ∧
      j₃ - log_scale_index (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + log_scale_index (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have h_loc_110 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := window_monotonicity_estimate (F := log_window_weight e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - log_scale_index (1 / 20) h₀) (b := j₂ + log_scale_index (1 / 20) h₀)
    (c := j₃ - log_scale_index (1 / 20) h₀) (hi := j₃ + log_scale_index (1 / 20) h₀) weight_difference_bound (by omega)
    (fun t ht => log_window_weight_eq_zero he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => log_window_weight_eq_zero he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t mem_base_of_mem_dvr_localizations height_pair_one => log_window_weight_eq_one he (by norm_num) (by norm_num) hh h_loc_110 (Set.mem_Ico.2 ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩))
    (log_window_monotone_on_left he (by norm_num) (by norm_num) hh j₂ j₃)
    (log_window_antitone_on_right he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [log_interval_term, if_pos hμ, ← le_floor_log_iff hβ' hh hμ p, ← floor_log_lt_iff hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem uniform_bound_of_monic_family (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have h_loc_110 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [log_interval_term, if_pos hμ] at h0 h1
  rw [← le_floor_log_iff hβ' hh hμ, ← floor_log_lt_iff hβ' hh hμ, ← le_floor_log_iff hβ' hh hμ,
    ← floor_log_lt_iff hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - log_scale_index (1 / 20) h₀ ∨ j₃ + log_scale_index (1 / 20) h₀ ≤ t
  · exfalso
    have := log_window_weight_eq_zero he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + log_scale_index (1 / 20) h₀ ≤ t ∧ t < j₃ - log_scale_index (1 / 20) h₀
    · exfalso
      have := log_window_weight_eq_one he (by norm_num) (by norm_num) hh h_loc_110 (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem lt_exp_of_log_term_pos (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [log_interval_term, if_pos hμ] at h0
  rw [← floor_log_lt_iff hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := log_window_weight_eq_zero he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem log_scale_interval_bound (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    log_interval_term e (1 / 20) h₀ β' 0 j₂ μ = 1 - log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ := by
  have h_loc_110 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← le_floor_log_iff hβ' hh hμ] at hlo
  rw [← floor_log_lt_iff hβ' hh hμ] at hhi
  rw [log_interval_term, log_interval_term, if_pos hμ, if_pos hμ]
  have log_height_add_le_of_finrank_le := log_window_add (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [log_window_weight_eq_one he (by norm_num) (by norm_num) hh h_loc_110 (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at log_height_add_le_of_finrank_le
  linarith

theorem log_term_zero_of_ge (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    log_interval_term e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← le_floor_log_iff hβ' hh hμ] at hhi
  rw [log_interval_term, if_pos hμ]
  exact log_window_weight_eq_zero he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem log_term_zero_of_lt (he : LipschitzCutoff (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(log_scale_index (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    log_interval_term e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold log_interval_term
  split_ifs with hμ
  · rw [← floor_log_lt_iff hβ' hh hμ] at hlo
    exact log_window_weight_eq_zero he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end LogarithmicIntegral_1
end com_125
