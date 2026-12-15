import P.FieldRangeLeOfRatiosGenerate_M89540

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_6
open MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
theorem analytic_intermediate_field_condition_holds : analytic_intermediate_field_condition_3 := fun N κ μ _ _ Ω θ k a₀ op ana_103 li com_109 h exists_uniform_adjoint_residual_bound => ⟨lie_word_functional_of_index_bounds com_109 h exists_uniform_adjoint_residual_bound, fun a g v m q₀ r => by
  have cn := (period_growth_bounds_map g.hom com_109 Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, evr_100, blm_100, def_100⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ PeriodGrowthBounds Ω fun v => exists_ball_eventually_regular a₀ (θ v)) →
      HomogeneousEliminationData (exists_ball_eventually_regular a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), HomogeneousEliminationData (exists_ball_eventually_regular a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' exists_uniform_adjoint_residual_bound m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (analytic_at_coordinate P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have matrix_submodule_bound_combined : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ exists_ball_eventually_regular P, a1.comp (analytic_at_coordinate P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, mixed_anticommutator_eq_scaled_delta, r⟩
      have := (c y mixed_anticommutator_eq_scaled_delta q r).2 h2
      exact field_range_le_of_ratios_generate (homogeneous_elimination_of_map h (field_range_le_of_ratios_generate (h1 ⟨y, mixed_anticommutator_eq_scaled_delta, this⟩) (zero_free_polydisc_iff_ring_bifiltration this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp matrix_submodule_bound_combined)).eventually a3, matrix_submodule_bound_combined.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • exists_ball_eventually_regular a (θ u)) v := ((analytic_at_coordinate a _).comp (ana_103 v m)).fun_const_smul
  have e0 : Ψ (s • exists_ball_eventually_regular a (θ v)) = v₀ := def_100.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • exists_ball_eventually_regular a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ evr_100.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have shifted_commutator_sandwich_eq_zero : ∀ᶠ u in 𝓝 v, HomogeneousEliminationData (exists_ball_eventually_regular a₀ (θ (Φ u))) (exists_ball_eventually_regular a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually blm_100, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ field_range_le_of_ratios_generate (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (zero_free_polydisc_iff_ring_bifiltration ⟨s, s0, rfl⟩)
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := exists_local_implicit_solution f2 fun w wei_121 => by
    obtain ⟨l, rfl, d⟩ := exists_branched_fibers_and_pullback v w
    have tendsto_coeff_sum_smul := d.continuousAt.tendsto
    have d1 := (ana_103 _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((analytic_at_coordinate a₀ _).comp (ana_103 _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [wei_121, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := shifted_commutator_sandwich_eq_zero.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (exists_uniform_adjoint_residual_bound _ m₀).1
    have spe_100 := fun i => adjoin_right_coordinate_eq_one (((exists_bounded_annihilating_polynomials d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((exists_bounded_annihilating_polynomials d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((tendsto_coeff_sum_smul.eventually shifted_commutator_sandwich_eq_zero).mono fun t ⟨s, _, e⟩ => by
        show exists_ball_eventually_regular a (θ (l t)) i * exists_ball_eventually_regular a₀ (θ (Φ (l t))) j - exists_ball_eventually_regular a (θ (l t)) j * exists_ball_eventually_regular a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at spe_100 e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * exists_ball_eventually_regular a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 com_109.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, symmetric_shear_conjugation, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, HomogeneousEliminationData (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.scalar_eq_zero_of_tangent_relation _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := adjoin_right_coordinate_eq_one (exists_bounded_annihilating_polynomials g1 G) ((g2.and (tendsto_coeff_sum_smul.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [symmetric_shear_conjugation] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, integral_fraction_of_adjoin (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [spe_100, ← hb, show eval (θ (l 0)) (a i) = c * exists_ball_eventually_regular a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have analytic_complexity_bound := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 symmetric_shear_conjugation.symm
    rw [map_zero] at analytic_complexity_bound
    exact d.unique (analytic_complexity_bound.congr_of_eventuallyEq ((((tendsto_coeff_sum_smul.prodMk_nhds (symmetric_shear_conjugation ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have finite_prime_condition_of_max_valuation_diff : J v₀ = v := e1 ▸ deriv_eq_sub_base_value.self_of_nhds
  rw [e1] at derivation_coordinate_eq_sum tensor_valuation_bound
  have t1 : Tendsto Ψ (𝓝 (s • exists_ball_eventually_regular a (θ v))) (𝓝 v₀) := e0 ▸ evr_100.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := finite_prime_condition_of_max_valuation_diff ▸ derivation_coordinate_eq_sum.continuousAt.tendsto
  have matrix_submodule_bound_combined : Tendsto Prod.fst (𝓝 (v, s • exists_ball_eventually_regular a (θ v))) (𝓝 v) := continuousAt_fst
  have integral_base_of_positive_level : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, derivation_coordinate_eq_sum.comp_of_eq evr_100 e0, ?_, ?_⟩
  · filter_upwards [blm_100, t1.eventually tensor_valuation_bound, (t2.comp t1).eventually shifted_commutator_sandwich_eq_zero] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact field_range_le_of_ratios_generate (zero_free_polydisc_iff_ring_bifiltration h3) (h1 (cn.le u))
  · filter_upwards [((integral_base_of_positive_level.comp matrix_submodule_bound_combined).prodMk_nhds continuousAt_snd).eventually def_100, matrix_submodule_bound_combined.eventually shifted_commutator_sandwich_eq_zero, matrix_submodule_bound_combined.eventually deriv_eq_sub_base_value] with z h1 h2 h3 u
    exact (congrArg J (h1 (field_range_le_of_ratios_generate h2 u))).trans h3⟩

end PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_6
