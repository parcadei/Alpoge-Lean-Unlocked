module
public import P.InvariantSiegelFamily_M88393
import P.HomogeneousEliminationData_M68397
import P.DistNormalizeLeOfZero_M88122
public import P.AffineRelationSystem_M06503
public import P.ExistsGroupFactorization_M78171

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
theorem _root_.w_arith.ResidueBasisLifts.eventually_number_field_approximation : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, NumberFieldApproximationData s.weight_pairing_of_twisted_conjugacy s.lam := by
  filter_upwards [w_arith.ResidueBasisLifts.eval_threshold_atom 3 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 0 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine exists_group_factorization (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.w_arith.ResidueBasisLifts.eventually_half_inv_le_sqrt_and_sqrt_le_inv : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, s.t⁻¹ / 2 ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ∧ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ s.t⁻¹ := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_number_field_approximation,
    w_arith.ResidueBasisLifts.eval_threshold_atom 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.weight_pairing_of_twisted_conjugacy = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.abs_entry_list_prod_le⟩⟩
  have := h.half_le_step
  rw [e] at this ⊢
  nlinarith
theorem _root_.w_arith.ResidueBasisLifts.eventually_scaled_lower_bound : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, 0 ≤ (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ∧
    (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ s.lam := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_number_field_approximation,
    w_arith.ResidueBasisLifts.eval_threshold_atom 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 0 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [h.lower_scale_ge]
  have h₄ : 0 ≤ det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy := by linarith [h.half_le_step, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.abs_entry_list_prod_le, h.small]
    _ = s.lam := by ring
section EquivariantPeriodMap
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n j : ℕ} {lam η α : ℝ} (T : Tow_100 W n lam η)
end EquivariantPeriodMap
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
