module

public import P.ExistsFiniteFiberOffExceptionalSet_M74690

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.FiniteSpaceMass

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6 ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem direct_sum_observable_comp {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : characteristic_locus → Γ) :
    (value_direct_sum_ge_log_card (fun _ => weighted_observable_family (w := w) 1 f) n).Y X = (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o))
    rw [Nat.cast_zero, MetricCone.zero_smul']
  | succ n ih =>
    show (value_direct_sum_ge_log_card (fun _ => weighted_observable_family (w := w) 1 f) n).Y X ⊞₂ (weighted_observable_family (w := w) 1 f).Y X = _
    rw [ih, weighted_observable_identity, Ari_102.MetricCone.smul_add_smul_same]
    push_cast
    rfl

theorem square_corner_add_observable {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    SquareCornerBounds (add (value_direct_sum_ge_log_card (fun _ => weighted_observable_family (w := w) 1 T) r) (weighted_observable_family ρ₀ T)) (invariant_siegel_family ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((value_direct_sum_ge_log_card (fun _ => weighted_observable_family (w := w) 1 T) r).Y X ⊞₂ (weighted_observable_family (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)) ≤ 0
  rw [direct_sum_observable_comp, weighted_observable_identity, Ari_102.MetricCone.smul_add_smul_same, dist_self]

end ExtendedRiemannHypothesis_1.complex_period_condition.FiniteSpaceMass
