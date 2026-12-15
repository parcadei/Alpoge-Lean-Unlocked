import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1
namespace Core

open Complex

def complex_exponential_condition (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

noncomputable def exists_uniform_lattice_sum_bound_1 (F : ℂ → ℂ) (g : ℂ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ

noncomputable def weighted_functional (F : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ

noncomputable def real_exp_kernel (x t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then (x - 2) * (t - 1) else if t ≤ x then x - t else 0

noncomputable def complex_exp_kernel (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..x, ((real_exp_kernel x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)

end Core
end Deduction_1
