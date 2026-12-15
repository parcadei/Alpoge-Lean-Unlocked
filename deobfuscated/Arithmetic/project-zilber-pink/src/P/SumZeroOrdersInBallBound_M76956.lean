import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.AnalyticOrderNeTop_M08201

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

theorem sum_zero_orders_in_ball_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) (r M : ℝ)
    (hr : 0 < r) (hM : 1 ≤ M) (hb : ∀ z : ℂ, ‖z - s₀‖ = 2 * r → ‖F z‖ ≤ M) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, F ρ = 0 ∧ ‖ρ - s₀‖ ≤ r) :
    ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) ≤ Real.log (M / ‖F s₀‖) / Real.log 2 := by
  have rea_104 : |2 * r| = 2 * r := abs_of_pos (by linarith)
  have hr1 : |r| = r := abs_of_pos hr
  have hA : AnalyticOnNhd ℂ F (closedBall s₀ |2 * r|) := fun z _ => hF.analyticAt z
  have hA' : AnalyticOnNhd ℂ F (closedBall s₀ r) := fun z _ => hF.analyticAt z
  have key := hA.sum_divisor_le (c := s₀) (r := r) (R := 2 * r) (M := M)
    (by rw [hr1]; exact hr) (by rw [hr1, rea_104]; linarith) hM h₀
    (by
      intro z hz
      rw [rea_104, mem_sphere_iff_norm] at hz
      exact hb z hz)
  rw [show 2 * r / r = 2 by field_simp, hr1] at key
  set D := MeromorphicOn.divisor F (closedBall s₀ r) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall s₀ r)
  have h_loc_6198 : ∀ ρ ∈ T, D ρ = (analyticOrderNatAt F ρ : ℤ) := by
    intro ρ hρ
    have hmem : ρ ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm]; exact (hT ρ hρ).2
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA' hmem, ← coe_analytic_order_nat_eq_order F hF s₀ h₀ ρ]
    simp
  have hsub : T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, h_loc_6198 ρ hρ]
    have := analytic_order_pos_of_zero F hF s₀ h₀ ρ (hT ρ hρ).1
    omega
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA' u
  have hsum : ∑ ρ ∈ T, D ρ ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum D hfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  have hcast : ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) = ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl h_loc_6198]
    push_cast
    rfl
  rw [hcast]
  calc ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum
    _ ≤ _ := key

end is_admissible_height_set
end Core
end Deduction_1
