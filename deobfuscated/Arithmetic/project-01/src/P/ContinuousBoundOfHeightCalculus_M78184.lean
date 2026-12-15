import P.BoundedLatticePairsOfMem_M20449
import P.ContDiffAtPairing_M89662

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuous_bound_of_height_calculus : PolynomialHeightCalculus → weighted_family_zero_level_condition := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have eigenvalue_valuation_eq_of_integral_left_mul := o.box_residue
  have fl := o.first_variable_not_mem_ideal
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.spanning_family_vanishing_criterion n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.AnalyticPolynomials_1 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have commuting_span_involution_bound := (h y hy).2.1
  have z : completion_tuple b ((K (G y)).translated_coordinate_estimate (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : charted_operator_condition (Z (G y)) μ := fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).integral_of_derivation_valuation_bounds c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have mul_idempotent_both := (pr y hy).metric c p x hc hp
    refine ⟨c, -eval_and_directional_vanish_of_mem_span p Y, wedge_derivative_formula p, fun z => -(matrix_family_bilinear_form (p z) (Y z) / matrix_family_bilinear_form (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, mul_idempotent_both] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, mul_idempotent_both, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (ValuedPolynomial_2.cont_diff_at_pairing h1.1.1 h3).mul ((ValuedPolynomial_2.cont_diff_at_pairing h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [ValuedPolynomial_2.nat_abs_eval_le_1, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (commuting_span_involution_bound.analytic_germ_comparison_1.2 (π (G y) x)).1 (by rw [← commuting_span_involution_bound.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.mv_polynomial_differential_condition n a _ _ _ _ _ commuting_span_involution_bound μ (o.rational_valuation_subring n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) commuting_span_involution_bound.top nz z
    (((o.polynomial_differentiation_condition_1 n a _ _ _ _ _ commuting_span_involution_bound).2.2.2.2.1 μ).2.2 hm))
  exact o.AnalyticPolynomialBounds n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties_1.centralizes_rational_vector
