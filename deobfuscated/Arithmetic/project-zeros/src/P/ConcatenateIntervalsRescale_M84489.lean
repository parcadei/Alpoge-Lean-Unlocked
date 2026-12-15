module

public import P.DiscretizedProfile_M23841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem concatenate_intervals_rescale (P : RootEnumerationCertificate) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals P h η j μ = RootEnumerationCertificate.concatenate_intervals P 1 η j (μ / h) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem indexed_sign_order_apply_1 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    indexed_sign_order (n := k) f h η r h β i j μ = indexed_sign_order (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [indexed_sign_order, sign_order_of_profiles, coordinate_weight_family, local_weight_1, Finset.sum_apply, concatenate_intervals_rescale _ hh, e]

theorem discretized_profile_rescale (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    discretized_profile (fun j μ => t j (μ / h)) h η m = discretized_profile t 1 η m := by
  classical
  funext k'
  unfold discretized_profile
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
