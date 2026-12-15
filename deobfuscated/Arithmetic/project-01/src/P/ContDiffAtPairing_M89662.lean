import P.HomogeneousEliminationData_M21129

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem ValuedPolynomial_2.cont_diff_at_pairing {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => matrix_family_bilinear_form (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem ValuedPolynomial_2.nat_abs_eval_le_1 {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : exists_simple_lie_algebra_realization l (fun z => -f z) z = -exists_simple_lie_algebra_realization l f z := by
  simp only [exists_simple_lie_algebra_realization, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem analytic_differential_of_ring : differential_continuity_condition_11 → elimination_analytic_regularity → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → differential_system_condition → linear_independence_space → unit_weight_zero_level_condition := by
  rintro submodule_estimate_of_analytic_bounds fl valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul cartan_sum_bracket_generators cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (valuation_bound_polynomial_eval n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (valuation_bound_polynomial_eval n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, def_101, ist_100⟩ := cartan_sum_bracket_generators n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : completion_tuple b ((K (G y)).translated_coordinate_estimate μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := submodule_estimate_of_analytic_bounds n _ Γ _ (K (G y)) _ b fr μ Ω def_101 ist_100 z fun x => by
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
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties_1.centralizes_rational_vector
