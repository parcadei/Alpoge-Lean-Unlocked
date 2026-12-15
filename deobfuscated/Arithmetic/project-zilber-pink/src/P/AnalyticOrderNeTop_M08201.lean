import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

theorem analytic_order_ne_top (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have h0 : analyticOrderAt F s₀ ≠ ⊤ := by
    rw [(hF.analyticAt s₀).analyticOrderAt_eq_zero.2 h₀]
    exact ENat.zero_ne_top
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₀)
    (Set.mem_univ z) h0

theorem coe_analytic_order_nat_eq_order (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : ((analyticOrderNatAt F z : ℕ) : ℕ∞) = analyticOrderAt F z := by
  exact Nat.cast_analyticOrderNatAt (analytic_order_ne_top F hF s₀ h₀ z)

theorem analytic_order_pos_of_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (ρ : ℂ) (hρ : F ρ = 0) : 0 < analyticOrderNatAt F ρ := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := coe_analytic_order_nat_eq_order F hF s₀ h₀ ρ
  rw [h, Nat.cast_zero] at h1
  exact ((hF.analyticAt ρ).analyticOrderAt_eq_zero.1 h1.symm) hρ

theorem finite_zeros_closed_ball (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (c : ℂ) (r : ℝ) : {ρ : ℂ | F ρ = 0 ∧ ‖ρ - c‖ ≤ r}.Finite := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have hc := hA.preimage_zero_mem_codiscrete (x := s₀) h₀
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).1
  have hdi : IsDiscrete (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).2
  have hfin : (closedBall c r ∩ F ⁻¹' {0}).Finite :=
    ((isCompact_closedBall c r).inter_right nonvanishing_on_closed_ball_of_frequently).finite (hdi.mono Set.inter_subset_right)
  refine hfin.subset ?_
  intro ρ hρ
  exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hρ.2, by simpa using hρ.1⟩

theorem countable_zero_set (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) :
    {ρ : ℂ | F ρ = 0}.Countable := by
  have : {ρ : ℂ | F ρ = 0} ⊆ ⋃ n : ℕ, {ρ : ℂ | F ρ = 0 ∧ ‖ρ - 0‖ ≤ (n : ℝ)} := by
    intro ρ hρ
    exact Set.mem_iUnion.2 ⟨⌈‖ρ‖⌉₊, hρ, by simpa using Nat.le_ceil ‖ρ‖⟩
  exact (Set.countable_iUnion fun n : ℕ =>
    (finite_zeros_closed_ball F hF s₀ h₀ 0 (n : ℝ)).countable).mono this

end is_admissible_height_set
end Core
end Deduction_1
