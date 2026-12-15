module
public import P.LogNormCondition_M55717

@[expose] public section

namespace w_arith.tower_pairing_criterion.finite_feature_condition

namespace ultrametric_norm_condition

theorem max_sub_le_of_add_le {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (h_loc_21985 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end ultrametric_norm_condition

theorem ultrametric_estimate : ultrametric_norm_condition := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ h_loc_12475 h h' hΔ h_loc_21985 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (ultrametric_norm_condition.max_sub_le_of_add_le (h w) (h' w) (hΔ w) (h_loc_21985 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end w_arith.tower_pairing_criterion.finite_feature_condition
