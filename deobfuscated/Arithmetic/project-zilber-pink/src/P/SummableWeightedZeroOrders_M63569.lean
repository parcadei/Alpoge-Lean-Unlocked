import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.ZeroCountGrowthBound_M39571
import P.SummableWeightedInversePowers_M57780
import P.ExistsMinimalPrimeSeparators_M36642

namespace Deduction_1
namespace Core

open Complex

theorem summable_weighted_zero_orders_1 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := is_admissible_height_set.zero_count_growth_bound F hF hG s₀ h₀
  refine is_admissible_height_set.summable_weighted_inverse_powers (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro ρ hρ
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    exact ⟨x.2, hT x hx⟩)
  simpa [Finset.sum_map] using h

theorem summable_zero_orders_of_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (g : ℂ → ℂ) (K : ℝ)
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
  have hs := summable_weighted_zero_orders_1 F hF hG s₀ h₀
  refine Summable.of_norm_bounded (hs.mul_left K) (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg ρ ρ.2) (Nat.cast_nonneg _)
    _ = K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by ring

theorem log_derivative_sub_eq_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = exists_uniform_lattice_sum_bound_1 F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  exact is_admissible_height_set.log_deriv_sub_eq_zero_sum F hF hG s s₀ hs hs₀

end Core
end Deduction_1
