import P.IsIntegralOfPrimeLocalTests_M62199
import P.FderivBlockComponent_M01430

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuous_differential_of_hypotheses_1 : DifferentialHypotheses → differentiability_hypothesis_2 := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨def_101, -, -, -, -, -, -, uniform_pair_independence, permuted_coordinate_valuation_gap⟩ := C.ContinuousDifferentiation n V G Z K
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := C.number_field_extension_property n V G Z
  obtain ⟨r1, -, add_le_mul_add_div, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, lift_compatibility_of_intertwining⟩ := C.assemble_complex_blocks n V G
  have cont_diff_at_smul_fderiv_apply : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → is_regular_section c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : AnalyticLocalSection n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, ResidueBasisLifts μ c W x → ∀ᶠ y in 𝓝 (c x), G.section_operator_1 (fun x => G.translated_coordinate_estimate (μ x)) c y = G.translated_coordinate_estimate (fderiv ℝ W y) ∧ G.section_operator_1 (fun x => G.section_operator (μ x)) c y = G.section_operator (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((matrix_submodule_bound_combined c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (coordinate_field.exists_translate_same_section_operator G q.2.2).1,
      ((matrix_submodule_bound_combined c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (coordinate_field.exists_translate_same_section_operator G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.translated_coordinate_estimate μ s) x = G.translated_coordinate_estimate (μ x) (K.ι s x) := def_101 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, cont_diff_at_smul_fderiv_apply h.1, h.2.1, ((coordinate_field.cont_diff_translated_coordinate G).contDiffAt.comp _ (coordinate_field.fderiv_block_component h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.section_operator μ s) x = G.section_operator (μ x) (K.ι s x) := def_101 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, cont_diff_at_smul_fderiv_apply h.1, h.2.1, ((coordinate_field.cont_diff_section_operator G).contDiffAt.comp _ (coordinate_field.fderiv_block_component h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have theta_conjugation_inverse_matrix : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := def_101 _ (integral_base_of_positive_level _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (cont_diff_at_smul_fderiv_apply hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (cont_diff_at_smul_fderiv_apply hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.section_operator_1 a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (cont_diff_at_smul_fderiv_apply hc) y hy).1 a).2.1 _
  have e1 := fun s (c : AnalyticLocalSection n Z.M) (hc : differentiable_chart_transitions c) y (hy : y ∈ c.target) =>
    (C.decode_assignment n V G _ y ((add_le_mul_add_div _ ((K.range _).1 ⟨s, rfl⟩)).2 c (cont_diff_at_smul_fderiv_apply hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.translated_coordinate_estimate μ (K.P.disjoint_average_norm_dist_bounds s))) c (c x) = G.rep (K.ι (K.P.disjoint_average_norm_dist_bounds (K.translated_coordinate_estimate μ s))) c (c x)
    rw [act (a := fun x => G.translated_coordinate_estimate (μ x)) a1 _ c h.1 _ m, (permuted_coordinate_valuation_gap c _ h.1 _ m).1, (permuted_coordinate_valuation_gap c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact coordinate_field.local_submodule_congr_eventually_eq G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.translated_coordinate_estimate (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.translated_coordinate_estimate μ s) - K.translated_coordinate_estimate μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.translated_coordinate_estimate μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, theta_conjugation_inverse_matrix, a1, a1, theta_conjugation_inverse_matrix]
    exact DFunLike.congr_fun (lift_compatibility_of_intertwining (μ x)).1 (K.ι s x)
  · rw [uniform_pair_independence, uniform_pair_independence]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (lift_compatibility_of_intertwining (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have exists_uniform_adjoint_residual_bound := fun (c : AnalyticLocalSection n Z.M) (hc : differentiable_chart_transitions c) y (hy : y ∈ c.target) => (matrix_submodule_bound_combined c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.frobenius_descent_of_stable (fun x => G.exists_uniform_adjoint_residual_bound (w x)) s) x = G.exists_uniform_adjoint_residual_bound (w x) (K.ι s x) := def_101 _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, cont_diff_at_smul_fderiv_apply h.1, h.2.1, ((coordinate_field.cont_diff_adjoint_residual G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (exists_uniform_adjoint_residual_bound c h.1))⟩)
  refine ⟨K.frobenius_descent_of_stable fun x => G.exists_uniform_adjoint_residual_bound (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.frobenius_descent_of_stable (fun x => G.exists_uniform_adjoint_residual_bound (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.translated_coordinate_estimate μ s)) c (c x) = G.rep (K.ι (K.P.disjoint_average_norm_dist_bounds (Y s) + Y (K.P.disjoint_average_norm_dist_bounds s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.translated_coordinate_estimate (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.exists_uniform_adjoint_residual_bound (w x)) a3 _ c h.1 _ m, (permuted_coordinate_valuation_gap c _ h.1 _ m).1, (permuted_coordinate_valuation_gap c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    exists_uniform_adjoint_residual_bound c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (coordinate_field.local_submodule_congr_eventually_eq G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.exists_uniform_adjoint_residual_bound (w x)) a3 s c h.1 y q, exists_uniform_adjoint_residual_bound c h.1 y q]))
end ProjectiveVarieties_1.centralizes_rational_vector
