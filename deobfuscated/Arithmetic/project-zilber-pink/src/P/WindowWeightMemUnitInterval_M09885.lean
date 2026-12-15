module
public import P.LogWindowWeightEqZero_M24022
public import P.MeasurableIndexedTransform_M94669
public import P.ConjugateProjectorIntertwining_M38376
public import P.EvalWeightedHomogeneousScale_M70872

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.LogIntegrability_1
open com_125

theorem window_weight_mem_unit_interval {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold log_interval_term
  split_ifs
  · exact log_window_weight_mem_unit_interval (scaled_error_lipschitz_cutoff (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem scaled_error_interval_estimate {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) h₀) * h₀) ≤ μ) :
    log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold log_interval_term
  simp only [hμ0, ↓reduceIte]
  apply log_window_weight_eq_zero (scaled_error_lipschitz_cutoff (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + log_scale_index (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + log_scale_index (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (log_scale_index (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem log_interval_term_integral_bound {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) h₀) * h₀) with ht
  have exc_101 : 0 ≤ t := by positivity
  set φ := log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := window_weight_mem_unit_interval (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, log_interval_term, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (scaled_error_interval_estimate hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [exc_101]

theorem measurable_log_interval_term_2 (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold log_interval_term
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (log_window_weight (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem log_interval_term_coe_bound {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    nonnegative_function_family_bound 1 (profile_sequence fun μ => (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((profile_sequence (fun μ => (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := window_weight_mem_unit_interval (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [profile_sequence]
    split_ifs
    · exact (measurable_log_interval_term_2 ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [profile_sequence]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [profile_sequence]
  · intro n hn
    simp [profile_sequence, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [profile_sequence, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [profile_sequence]

theorem log_interval_term_diag (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold log_interval_term log_window_weight
  simp

theorem dyadic_profile_sequence (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
      (conjugate_projector_intertwining (2 ^ h) α (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have h_loc_24996 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
      (conjugate_projector_intertwining (2 ^ h) α (log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [log_interval_term_diag, conjugate_projector_intertwining, profile_sequence, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_loc_24996]
  intro X _
  exact (w.prime_weight_estimate_zero ω hS 1 _).mono hB he

theorem profile_sequence_cutoff_eq {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((profile_sequence (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [profile_sequence, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', conjugate_projector_intertwining, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [profile_sequence, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end com_125.LogIntegrability_1
