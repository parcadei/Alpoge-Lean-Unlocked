import P.WedgeDerivativePullbackSmul_M39739
import P.GradedFractionGenerators_M39838

open MvPolynomial

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_indices_of_analytic_ring : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → local_function_bound_1 := fun o pa σ J J' _ p U G G' P commuting_span_involution_bound ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P commuting_span_involution_bound
  obtain ⟨d, A, h1, h2⟩ := polynomial_map_differential_condition.prime_specialization_of_uniformizer (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.PolynomialReduction_3 _ _ (G' t) x).2.2.2.2 _ (commuting_span_involution_bound.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.log_product_ratio_le_matrix_bound _ _ _ _ _ _ J' U G' commuting_span_involution_bound.top t ht x hx
      obtain ⟨β, hβ⟩ := ((commuting_span_involution_bound.patch t ht).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) x ((o.PolynomialReduction_3 _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).transfer_invariant_valuation_predicate, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end ProjectiveVarieties_1.centralizes_rational_vector
