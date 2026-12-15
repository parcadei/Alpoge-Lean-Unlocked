import P.ValuationComparisonOfLinearForms_M51998
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IrreducibilityBoundOfIntertwining_M73077
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : ScaledLaurentMonomialData n m R} {U J : RingExtensionWithParameters p W m}
theorem ideal_matrix_of_integrality (h : growth_subalgebra.valuative_ideal_condition) (h' : growth_subalgebra.ideal_valuation_condition_3) (ex : uni_109) (el : polynomial_integrality_principle) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (cl : ideal_representation_condition) (e1 : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (fb : ideal_condition) : matrix_ideal_condition_8 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, affine_lie_morphism_of_torsion_fixed⟩ := irreducibility_bound_of_intertwining h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U exists_nonarchimedean_approximation h_le_7245 I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, valuation_endomorphism_zero⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, map_mul_eq_one_1 σ⟩, valuation_endomorphism_zero⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U exists_nonarchimedean_approximation h_le_7245).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], comm_ring_condition p T → SeparatedWeightHypotheses H T := fun P => (κ.exists_factorial_unit_threshold_of_std _ (is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix P))).1
  obtain ⟨u, weighted_projectors_mul_inverse, -, h_loc_16674⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := exists_integral_lift_algebra ex el hp hc κ affine_lie_morphism_of_torsion_fixed U.pad I.ok.1.pad.2 weighted_projectors_mul_inverse (hu u h_loc_16674) k
  let V : RingExtensionWithParameters p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ ring_hom_condition_comp U.exists_unique_adic_variable_lift b.exists_unique_adic_variable_lift⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V exists_nonarchimedean_approximation
  obtain ⟨η, h_le_4011, hη⟩ := exists_idempotent_of_prime_components hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, exists_injective_matrix_extension, uniform_bound_self_adjoint_integral_matrix, ub⟩ := loc η
  have hm' : SurjectiveParabolicLieEndomorphism U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have period_growth_1 : I'.c.φ.comp π = π.comp ψ := comp_eq_of_restriction el hp b.pad b.exists_unique_adic_variable_lift J.pad b.affine_lie_morphism_of_torsion_fixed I'.ok.1.pad.2 b.adjoint_commutator_estimate φ'
  have compatible_lift_of_unit_eval : integral_transform_condition H (g.map π) := ⟨product_field_automorphism_map b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := paired_bounds_base_change period_growth_1 b.eq
  obtain ⟨I₁, x₁, e₁⟩ := valuation_comparison_of_linear_forms spe_100 exists_nonarchimedean_approximation (γ J.pad) w I' (map_aeval_matrix (map_aeval_matrix weighted_projectors_mul_inverse i) π) (by rw [G', h_loc_16674, Matrix.map_mul, map_canonical_polynomial]; rfl)
    (map_aeval_matrix b.aut π) compatible_lift_of_unit_eval sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (finite_of_finite_mod_prime π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f h_loc_14783 h_loc_2231 ⟨v, measure_estimate_of_continuous_graph, exists_invariant_of_bounded_degree, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := exists_injective_matrix_extension y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π h_le_4011).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := uniform_bound_self_adjoint_integral_matrix (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U exists_nonarchimedean_approximation).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := specialize_of_kernel_inclusion Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.lie_bracket_intertwining F f z
    have := dependent_pair_germ_bound z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := analytic_at_det_of_entries (map_aeval_matrix (transform_top_iff_automorphism.2 h_loc_14783.1) φ)
    have exists_residue_unit_generator := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map h_loc_2231 φ) d)
      (cm ▸ exists_leibniz_correction (exists_leibniz_correction bounded_complexity_ring_bifiltration (ring_bifiltration_of_pullback measure_estimate_of_continuous_graph)) h_loc_2231))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (controlled_fiber_map_comp_1 f₀ y exists_residue_unit_generator)
    have contract_wedge := map_mem_chart I.fr.1 y
    have de := analytic_at_det_of_entries (transform_top_iff_automorphism.2 contract_wedge.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', integral_transform_condition H θ' ∧ RingBifiltration H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, generated_function_algebra_mul h_loc_14783 (integral_transform_inv (γ P) contract_wedge),
      exists_leibniz_correction h_loc_2231 (exists_nonzero_product_inv_mem (induced_homology_map I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : com_120 φ (bounded_bilinear_relation_complexity p H μ A * u.map y) (bounded_bilinear_relation_complexity p H μ A * v) θ := mul_right_cancel_of_regular de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← map_map_of_commuting_square exists_residue_unit_generator.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, h_loc_16674, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, mul_assoc (θ.map φ)])
    have h_loc_12206 : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) θ := ⟨i'.1, comparison_of_bifiltration w P (map_aeval_matrix weighted_projectors_mul_inverse y) measure_estimate_of_continuous_graph f' c₁⟩
    rw [com_120, ← mul_assoc, ← bilinear_operator_commutes (map_aeval_matrix h_loc_12206 φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, determinant_product_equations_of_fintype⟩, graded_coordinate_value⟩ := b.un A φ y θ P l exists_residue_unit_generator.symm h_loc_12206 valuation_endomorphism_zero (by
      rw [← bilinear_left_cancel P.1 c₁]; simpa only [one_mul] using matrix_action_mul_eq_comp exists_invariant_of_bounded_degree (valuation_endomorphism_refl (g := θ)))
    obtain ⟨t, rfl, local_condition_of_not_dvd⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := specialize_of_kernel_inclusion M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (prime_mem_maximal_ideal P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (map_eq_of_prime_congruence determinant_product_equations_of_fintype p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact matrix_action_mul_eq_comp determinant_product_equations_of_fintype valuation_endomorphism_refl⟩, fun t' ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ => local_condition_of_not_dvd _ (graded_coordinate_value _ ⟨mixed_anticommutator_eq_scaled_delta, ?_⟩)⟩
    rw [ev, mixed_anticommutator_eq_scaled_delta] at y2
    exact valuation_endomorphism_cancel_right de y2
  · obtain ⟨f, hf, t⟩ := exists_rescaled_parameter_bounds el eval_eq_zero_of_aeval_eq_zero_of_indep hc κ exists_nonarchimedean_approximation σ ((spe_100 p W m U exists_nonarchimedean_approximation).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (map_aeval_matrix b.aut π) compatible_lift_of_unit_eval sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact matrix_action_mul_eq_comp t valuation_endomorphism_refl⟩
end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
