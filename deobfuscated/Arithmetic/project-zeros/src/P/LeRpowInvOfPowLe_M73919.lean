module
public import P.InvariantSiegelFamily_M68732

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.NonnegativeLogBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem le_rpow_inv_of_pow_le {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem valuation_matrix_precomp_congr {w : com_125.FlatUltrafilterModel} {Γ Δ Δ' : Type} (X : characteristic_locus → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f' (X o)) := by
  unfold witt_lift_matrix_condition
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem exp_le_mul_pow_div_pow {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end ExtendedRiemannHypothesis_1.Base.NonnegativeLogBounds
