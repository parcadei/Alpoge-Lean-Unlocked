module
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.AffineRelationSystem_M06503
public import P.ExistsRightInverseMinorBound_M22128

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
theorem _root_.w_arith.ResidueBasisLifts.eventually_counting_scale_bounds : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, CountingScaleBounds s := by
  filter_upwards [w_arith.ResidueBasisLifts.eval_threshold_atom 100 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.aeval_bind_of_aeval_eq 100 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_bounds] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace CountingScaleBounds
variable {s : Sc} (h : CountingScaleBounds s)
include h
end CountingScaleBounds
theorem _root_.w_arith.ResidueBasisLifts.uniform_log_bound_on_powers (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ k ≤ m,
    400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n h,
    w_arith.ResidueBasisLifts.eval_threshold_atom (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (w_arith.ResidueBasisLifts.arithmetic_family_scale_lower_bound n C₀ hm),
    w_arith.ResidueBasisLifts.eval_threshold_atom 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ := by
    have := Real.log_le_self (x := s.exists_valuation_adapted_coordinates n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.FinitePlacePairing at this
    linarith
  have ten_101 : (1 : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) :=
    calc ((s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.exists_valuation_adapted_coordinates n C₀ * s.exists_valuation_adapted_coordinates n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.exists_valuation_adapted_coordinates n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.exists_valuation_adapted_coordinates n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.FinitePlacePairing n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.FinitePlacePairing
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.w_arith.ResidueBasisLifts.one_le_valuation_coordinate_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, 1 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n h,
    w_arith.ResidueBasisLifts.eval_threshold_atom 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.FinitePlacePairing, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
