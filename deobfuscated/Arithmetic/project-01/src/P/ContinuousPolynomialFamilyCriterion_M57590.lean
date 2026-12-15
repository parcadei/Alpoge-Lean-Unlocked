import P.HomogeneousOfBihomogeneous_M23353
import P.Core_M64730

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

open MeasureTheory

theorem continuous_polynomial_family_criterion : independent_theta_polynomial_card_bound := by
  refine fun g M => (polynomial_elimination_criterion_3 g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (theta_polynomial_eval M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (differentiable_theta_value τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * theta_polynomial_eval M τ.1 G z = 0 := by simpa [theta_polynomial_eval] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, derivation_polynomial_values, fourier_coefficient_at_scale, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end NumberFieldEmbeddings_1
