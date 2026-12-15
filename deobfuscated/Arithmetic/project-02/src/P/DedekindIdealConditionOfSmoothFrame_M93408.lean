import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem dedekind_ideal_condition_of_smooth_frame : finite_span_bound_3 := by
  intro G h_loc_21030 h_le_1259 hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.monodromy_comparison_condition, (∀ a ∈ M.Pol_101 γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ h_loc_7845 hx
    obtain ⟨-, -, h_loc_12340, -⟩ := h_loc_21030 L Ω F t hB X b S M hM γ
    obtain ⟨exists_uniform_arithmetic_bound_1, -, -⟩ := h_le_1259 L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.valuation_eq_one_of_atlas_bounds G.has_100 w h_loc_7845, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, h_loc_12340, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (exists_uniform_arithmetic_bound_1 ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have h_mem_1530 : M.par (S.adj_100 β) ∈ M.Pol_101 β := by rw [← M.atlas_invariant_under_adjoint β]; exact (hM.par (S.adj_100 β)).1
  by_cases hy : w (M.par (S.adj_100 β)) = 1
  · refine Or.inr (Or.inl (key (S.adj_100 β) ?_ hy))
    rw [M.atlas_invariant_under_adjoint β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ h_mem_1530) hy⟩)

end w_arith.IntermediateFieldIndependence_2.Local_1
