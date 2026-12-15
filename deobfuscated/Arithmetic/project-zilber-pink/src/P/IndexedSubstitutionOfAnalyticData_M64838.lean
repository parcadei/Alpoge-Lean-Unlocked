import P.ExistsIntegralAdjointSeparator_M23222

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.S
open Matrix Complex Filter Topology MvPolynomial
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (E intertwining_condition annihilator_estimate_of_mem exists_chart_for_parameter_fiber local_parameter_action_1 matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {x y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k m r : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {s : ℂ}

theorem indexed_substitution_of_analytic_data (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (it : analytic_differentiability_condition_5) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (rk : etale_solution_power_invariance) : indexed_substitution_condition := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := auxiliary_polynomial_substitution_1 D K k r θ bs
  obtain ⟨⟨m, G⟩, lift_compatibility_of_intertwining, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := exists_local_modular_solution K ch weighted_projectors_mul_inverse it complex_differentiable_iff_antilinear_zero auxiliary_polynomial_substitution_1 bs (g1 _ lift_compatibility_of_intertwining)
  obtain ⟨R, hR⟩ := exists_multiple_of_eigenvalue_mem K complex_differentiable_iff_antilinear_zero Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one number_field_generation_bounds_self ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [exists_bounded_conjugate_fields] at c
  have hU : ∀ j, PairedRepresentationBounds K.V (1, K.cd y) (commutator_invariant_under_normalizer K k m θ G 1) (commutator_invariant_under_normalizer K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have galois_valuation_estimate := period_growth_mem_nhds K number_field_generation_bounds_self hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ GeneratedFunctionAlgebra (1, K.cd y) (commutator_invariant_under_normalizer K k m θ G 1) := fun i => GeneratedFunctionAlgebra.exists_complex_lattice_realization (U := commutator_invariant_under_normalizer K k m θ G 1) (.inl i)
  have exists_rational_intertwiner_of_weight_vanishing : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => hat_apply_coordinate K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => bounded_comparison_of_total_degree hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, le_one_sub_inv_mul⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ PeriodGrowthBounds K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [exists_rational_intertwiner_of_weight_vanishing s x hx, hat_apply_coordinate K hx, hat_apply_coordinate K hx, pow_mul, pow_mul]
      refine ⟨?_, ((le_one_sub_inv_mul _ x hx).2 ()).2⟩
      rw [(le_one_sub_inv_mul _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.P.one_matrix_action, show local_parameter D 1 = 1 from L.matrix_lift_one, analytic_on_complex_ball.P.automorphy_factor_one cn hx]
      simp
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := coordinate_derivative_of_simple_root hU mt (analytic_at_hat K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono galois_valuation_estimate e) (exists_integral_polynomial_simple_root a3 (by
      simpa only [exists_rational_intertwiner_of_weight_vanishing 1 y hy, one_pow, one_mul] using (le_one_sub_inv_mul 1 y hy).1) (e _ (mem_of_mem_nhds galois_valuation_estimate)).1)
    exact bounded_comparison_of_total_degree u1 mem_subfield_of_algebraic_sequence
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ lift_compatibility_of_intertwining)).2.2 a).2 l b).2.2 j G' h' :)
  refine GeneratedFunctionAlgebra.congr (mul_mem (GeneratedFunctionAlgebra.exists_complex_lattice_realization (.inr (.inr ()))) (sum_root_multiplicity_eq_degree (fun l => GeneratedFunctionAlgebra.exists_complex_lattice_realization (.inr (.inl (a, l)))) fun l => eval_jacobian_minor mt (P l))) ?_
  have ana_103 : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (det_and_adjugate_mem (𝓡 := analytic_germ_subalgebra _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => analytic_at_hat K hy ((ho y hy).2 i j)).1
  filter_upwards [galois_valuation_estimate, ana_103.continuousAt.eventually_ne (by rwa [matrix_hat_eq_pow_smul K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, pro_100, Sum.elim_inr, Sum.elim_inl, matrix_hat_eq_pow_smul K hx, exists_rational_intertwiner_of_weight_vanishing s x hx, eval2_smul_of_is_homogeneous (p1 _), ← p2 _ x hx] at n ⊢
  simp only [hat_apply_coordinate K hx]
  exact log_height_ratio_le n _ a b

end finite_scale_index.analytic_matrix_data.S
