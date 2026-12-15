import P.DetComplexMulReal_M29155
import P.IntegralEqLintegralFiberSum_M95006

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem finite_measure_derivative_condition : analytic_extension_condition_15 := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => DifferentiableIntegration.measurable_fiber_sum_of_continuous (f := meromorphic_factor (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (directional_order_condition.is_open_meromorphic_domain_1 (e i) (r / 2))
    (fun s hs => (directional_order_condition.differentiable_at_meromorphic_factor _ _ hs.1).differentiableWithinAt)
    (fun s hs => directional_order_condition.deriv_meromorphic_factor_ne_zero _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (directional_order_condition.meromorphic_domain_mono _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (directional_order_condition.meromorphic_domain_mono _ hρr hs)).1))
  have hm := (directional_order_condition.is_open_exceptional_region C.Δ (r / 2)).measurableSet
  rw [DifferentiableIntegration.integral_eq_lintegral_fiber_sum, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (DifferentiableIntegration.fiber_tsum_ae_lt_top sh hC hρ hg),
    lintegral_congr (DifferentiableIntegration.meromorphic_chart_fiber_sum h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
