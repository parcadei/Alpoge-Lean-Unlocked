import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_place_polynomial_estimate : submodule_group_condition_2 := by
  intro hP hM hN hS hG hL L Ω F _ _ _ _ _ _ t ht hg C hg' hV p hp h_loc_21325
  obtain ⟨hka, hde, h_loc_15485, -⟩ := hN L Ω F t ht hg C
  obtain ⟨-, -, exists_weighted_homogeneous_monic_relation⟩ := hM L Ω F t ht hg C
  obtain ⟨-, θ, -, -, hs, -⟩ := hP Ω F C.X
  obtain ⟨j, hj, c, hc, hF⟩ := hS Ω F C.X (hs hV) (10 ^ 6) (by omega)
  suffices h : mul_volume_ball_le_lintegral_of_circle_average p ≤ (1 + 1 / 1000) * C.mem_level_three_of_related by linarith [div_nonneg hde (by norm_num : (0 : ℝ) ≤ 1000)]
  refine hL (mul_volume_ball_le_lintegral_of_circle_average p) C.mem_level_three_of_related C.la (4 * prime_matrix_condition_of_siegel_geometry Ω F ^ 2) j c hka hj fun ε hε => ?_
  obtain ⟨c', hc'⟩ := h_loc_15485 ε hε
  refine ⟨2 * |c'|, fun n => ?_⟩
  refine (hG L Ω F t ht hg C p hp h_loc_21325 (12 * n + c) (12 * n + 24) (n * j) _ _ (by omega) (by omega) (hF n)
    (hc' _ (by push_cast; omega)) (hc' _ (by push_cast; omega))).trans (add_le_add (le_of_eq ?_) ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [exists_weighted_homogeneous_monic_relation _ (by push_cast; omega)]
    push_cast
    ring
  · push_cast
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ε * (24 * n + c + 24) := by positivity
      nlinarith [neg_abs_le c']
    · nlinarith [le_abs_self c']

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
