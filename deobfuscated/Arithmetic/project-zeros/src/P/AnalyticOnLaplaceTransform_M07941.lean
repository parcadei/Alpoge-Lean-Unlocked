module

public import P.IntegrableOnExpMulMono_M24095

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology
open com_125.DifferentiableIntegration_1

theorem analytic_on_laplace_transform {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (differentiable_on_complex_transform_1 hint).analyticOnNhd (is_open_right_half_plane_1 σ₀)

end com_125
