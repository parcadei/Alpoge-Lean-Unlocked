import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.analytic_on_complex_ball.Y finite_scale_index.N.AnalyticDerivatives
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation}

theorem exists_hermitian_quadratic_potential (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem has_deriv_at_scaled_matrix_zero (Z : complex_coordinate_condition D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : transform_compatible D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [IsHypersurfacePresentation.e2, L.ad_smul_of_comm_ring, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact exists_hermitian_quadratic_potential _ _ _
theorem one_le_inverse_branch_jacobian_bound {C t : ℝ} (valuation_det_le_of_span : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : complex_coordinate_condition D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, real_pair_transform_condition D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have weighted_projectors_mul_inverse := zilber_pink_height_bound_holds_2
  have ga : ∀ ζ : ℂ, ProductFieldAutomorphism D (D.e2 (ζ • Z)) := fun ζ => (weighted_projectors_mul_inverse D).1 _ (by rw [L.ad_smul_of_comm_ring, smul_pow, h3, smul_zero])
  have ana_103 : ∀ p : ℂ, theta_conjugation_relation (analytic_at_subalgebra p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → complex_coordinate_condition D.n ℂ, φ = fun ζ => D.co D.y₀ (transform_point D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap exists_bounded_polynomial_coefficients (ana_103 ζ) ga (chosen_value_spec (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have period_function_space : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, e_two_zero]
  have base_change_morphism : φ 0 = 0 := by rw [congrFun hφ 0, period_function_space, symplectic_transform_formula weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients identity_product_field_automorphism (real_pair_one exists_bounded_polynomial_coefficients), eq_zero_of_recursive_divisibility]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [base_change_morphism, mem_closedBall_zero_iff, congrFun hφ ζ]; exact valuation_det_le_of_span _ (chosen_value_spec (h ζ hζ)).1) t0
  obtain ⟨Φ, analytic_at_of_det_ne_zero, fderiv_coordinate_map, k⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients _ exists_bounded_polynomial_coefficients
  have extend_with_witnesses : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : transform_compatible D.n ℂ) := period_function_space
  have matrix_reduction_of_auxiliary_bounds := (has_deriv_at_scaled_matrix_zero Z).continuousAt.tendsto
  rw [extend_with_witnesses] at matrix_reduction_of_auxiliary_bounds
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (matrix_reduction_of_auxiliary_bounds.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, blm_100, def_100⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, symplectic_transform_formula weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (ga ζ) blm_100]
    exact def_100
  rw [ev.deriv_eq, (analytic_at_of_det_ne_zero.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (has_deriv_at_scaled_matrix_zero Z) extend_with_witnesses.symm).deriv] at b
  exact (congrArg norm (fderiv_coordinate_map Z rfl)).symm.trans_le b

end finite_scale_index.Z.PolynomialDifferentials_2
