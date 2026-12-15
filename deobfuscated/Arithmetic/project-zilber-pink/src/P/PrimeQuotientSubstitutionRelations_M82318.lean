import P.ExistsMonicDivisionDegreeBound_M57049
import P.ExistsFractionOfAdjoinEq_M67010

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.Ab
open Matrix Complex Filter Topology Metric
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D}

theorem exists_cone_coordinates_1 (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : monic_division_continuity_condition := fun D => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨G, h⟩ := fib_100.Ab.exists_fraction_of_adjoin_eq c hc ce analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem tendsto_chart_point_within (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.ana_103.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v wed_100 => (c.bij.1 v wed_100).1⟩
theorem mem_eval_image_iff (h : y ∈ D.X) {p : complex_coordinate_condition D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (tendsto_chart_point_within c h).eventually a, fun a => (((c.ana_103.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem analytic_iff_analytic_at_chart (h : y ∈ D.X) : analytic_at_point D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials c.B.mulVecLin _) b).congr
      ((((mem_eval_image_iff c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (holds_after_finite_extension.AnalyticMap_3.lower_right_block c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem prime_quotient_substitution_relations {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, tez_100, twm_100⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected twm_100
    ((((s twm_100).1.continuousAt.eventually_ne tez_100).and (isOpen_ball.eventually_mem twm_100)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem det_pow_mul_prod_det_eq (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) : analytic_differentiability_condition_5 := fun D f => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨-, -, -, -, m⟩ := dyadic_quadratic_valuation_bound D c
  refine ⟨(m f).trans ⟨fun a y h => (analytic_iff_analytic_at_chart c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((analytic_iff_analytic_at_chart c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (analytic_iff_analytic_at_chart c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.ana_103.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.ana_103.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (analytic_iff_analytic_at_chart c e.2).2 e.1, fun g b e => (prime_quotient_substitution_relations a ((analytic_iff_analytic_at_chart c h).1 b) ((mem_eval_image_iff c h).1 e)).imp
          (mem_eval_image_iff c h (p := fun x => f x = 0)).2 (mem_eval_image_iff c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (analytic_iff_analytic_at_chart c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (analytic_iff_analytic_at_chart c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.ana_103.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((mem_eval_image_iff c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end finite_scale_index.analytic_matrix_data.Ab
