module

public import P.DiscretizedProfile_M23841
public import P.ConcatenateIntervalsRescale_M84489

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem discretized_slice_eq {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    discretized_profile (slice D Θ (indexed_sign_order (n := k) f h η r h β i) α) h η m =
      discretized_profile (slice D Θ (indexed_sign_order (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (indexed_sign_order (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (indexed_sign_order (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, indexed_sign_order_apply_1 f hh η r β i j μ]
  rw [e, discretized_profile_rescale _ hh]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
