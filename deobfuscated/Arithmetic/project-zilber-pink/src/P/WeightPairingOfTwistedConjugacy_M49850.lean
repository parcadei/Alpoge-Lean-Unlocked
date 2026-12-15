import P.ExistsIntegralAdjointSeparator_M23222
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.S
open Matrix Complex Filter Topology MvPolynomial
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (E intertwining_condition annihilator_estimate_of_mem exists_chart_for_parameter_fiber local_parameter_action_1 matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {x y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k m r : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {s : ℂ}

theorem scalar_eq_zero_of_tangent_relation {M : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒯} (b : D.Base M θ 𝒯) (hy : y ∈ D.X)
    (a : ∀ i, AnalyticAt ℂ (fun v => θ (K.pt v) i) (K.cd y)) {v : Fin K.N → ℂ}
    (h : ∀ i, s * θ y i + fderiv ℂ (fun v => θ (K.pt v) i) (K.cd y) v = 0) : v = 0 := by_contra fun n => by
  obtain ⟨a1, a2, -⟩ := K.bij.2 y hy
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun t : ℂ => K.cd y + t • v)
    (by fun_prop) 0 _ (by simp)).eventually (K.op.1.eventually_mem a1))
  have e0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 ε0.ne'
  have m : ∀ t ∈ Metric.ball (0 : ℂ) 1, K.cd y + t • (ε : ℂ) • v ∈ K.Ω := fun t u => smul_smul t (ε : ℂ) v ▸ hε _ (by
    simpa [abs_of_pos ε0, ε0] using u)
  have c : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (K.pt (K.cd y + t • (ε : ℂ) • v)) i =
      (K.B *ᵥ K.cd y) i + t * (K.B *ᵥ (ε : ℂ) • v) i := fun i t u => by
    rw [← (K.bij.2 _ (K.bij.1 _ (m t u)).1).2.2, (K.bij.1 _ (m t u)).2, mulVec_add, mulVec_smul]
    rfl
  have z : K.cd y = K.cd y + (0 : ℂ) • (ε : ℂ) • v := by simp
  have := b.scalar_eq_zero_of_tangent_relation (fun t => K.pt (K.cd y + t • (ε : ℂ) • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (c i),
    fun t u => (K.bij.1 _ (m t u)).1, 2⁻¹, by norm_num, fun e => by
      have := ((K.bij.1 _ (m 2⁻¹ (by norm_num))).2.symm.trans (congrArg K.cd e)).trans (K.bij.1 _ (m 0 (by norm_num))).2
      simp [ε0.ne', n] at this⟩ (-(ε * s)) fun i => by
    refine ((a i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℂ)).smul_const ((ε : ℂ) • v)).const_add _) z).deriv.trans ?_
    simp only [← z, a2, one_smul, map_smul, smul_eq_mul]
    linear_combination ε * h i
  refine smul_ne_zero e0 n (K.op.2.2.2.1 (funext fun i => ?_))
  rw [mulVec_zero]
  exact ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).congr_of_eventuallyEq (Eventually.mono
    (Metric.ball_mem_nhds 0 one_pos) (c i))).deriv.trans (one_mul _) |>.symm.trans (this i)

theorem base_dimension_eq_cone_dimension (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : D.lie_subspace_compatible ⊤ D.y₀ ∧ D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = K.N := by
  have n : D.lie_subspace_compatible ⊤ D.y₀ := ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  have e : D.slice ⊤ D.y₀ = LinearMap.range K.B.mulVecLin := le_antisymm
    (fun _ ⟨_, v, a⟩ => ⟨K.A *ᵥ v, (mulVec_mulVec v K.B K.A).trans ((congrArg (· *ᵥ v) K.norm_bound_operator_action.2).trans a)⟩) fun _ ⟨v, a⟩ =>
      ⟨L.mem_cell_iff_scaled_bounds.2 fun _ => trivial, K.B *ᵥ v, (mulVec_mulVec v (D.pm D.y₀) K.B).trans ((congrArg (· *ᵥ v) K.op.2.2.2.2).trans a)⟩
  refine ⟨n, (count_le_succ_height_mul_pi D ⊤ _ n).2.2.2.2.2.2.1.symm.trans ?_⟩
  rw [e, LinearMap.finrank_range_of_inj K.op.2.2.2.1, Module.finrank_fin_fun]

theorem weight_pairing_of_twisted_conjugacy (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (it : analytic_differentiability_condition_5) (rk : RationalBoxApproximation.analytic_derivation_condition_2) : differential_measure_bound_by_function := by
  intro D K k r θ bs y hy
  obtain ⟨𝒯, b, -⟩ := bs.1
  have h := fun i => (it D _).1.1 (b.integral_of_derivation_valuation_bounds i).1 y hy
  have a := fun i => (Ab.analytic_iff_analytic_at_chart K.toHomogeneousConePresentation hy).1 (h i)
  have e : Module.finrank ℂ (ℂ × (Fin K.N → ℂ)) = K.N + 1 := by simp [add_comm]
  obtain ⟨I, hI⟩ := exists_independent_subfamily_span_eq e (fun i => (fderiv ℂ (K.hat 1 (θ · i)) (1, K.cd y)).toLinearMap) fun z u => by
    have u' := fun i => (fderiv_scalar_mul_at_one (a i) z).symm.trans (u i)
    simp only [(K.bij.2 y hy).2.1] at u'
    have v := scalar_eq_zero_of_tangent_relation K b hy a u'
    simp only [v, map_zero, add_zero] at u'
    exact Prod.ext ((smul_eq_zero.1 (funext u' : z.1 • θ y = 0)).resolve_right (b.model.ne y hy)) v
  obtain ⟨def_101, ist_100⟩ := exists_finite_valuation_neighborhood e (fun a => analytic_at_hat K hy (h (I a))) hI
  refine ⟨I, def_101, fun i => ?_⟩
  have q := rk D 3 _ θ 𝒯 three_pos dvd_rfl b ⊤ _ (base_dimension_eq_cone_dimension K count_le_succ_height_mul_pi).1
  rw [(base_dimension_eq_cone_dimension K count_le_succ_height_mul_pi).2] at q
  obtain ⟨R, local_pair_relation, hR⟩ := q fun a => X ((finSuccEquiv _ a).elim i I)
  obtain ⟨j, P, p1, p2, _, ⟨x, hx, rfl⟩, projection_eq_of_bracket_eq_zero⟩ := rel (S := (fun x a => θ x (a.elim i I)) '' D.X) (R := rename (finSuccEquiv _) R)
    (ist_100.ge (mem_map.2 (mem_of_superset (period_growth_mem_nhds K number_field_generation_bounds_self hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      exact ⟨s ^ 1, _, ⟨x, hx, rfl⟩, funext fun a => hat_apply_coordinate K (f := (θ · (I a))) hx⟩))))
    (mt (map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))).1 local_pair_relation) (by
      rintro s s0 _ ⟨x, hx, rfl⟩
      have := hR (s • θ x) ⟨s, s0, x, ⟨hx, L.mem_derivation_residue_set_top⟩, fun _ => by rw [pow_one]; rfl⟩
      rw [comp_aeval_apply] at this
      simp only [aeval_X] at this
      rw [eval_rename]
      exact this)
  exact ⟨j, P, p1, fun x hx => p2 _ ⟨x, hx, rfl⟩, x, hx, projection_eq_of_bracket_eq_zero⟩

end finite_scale_index.analytic_matrix_data.S
