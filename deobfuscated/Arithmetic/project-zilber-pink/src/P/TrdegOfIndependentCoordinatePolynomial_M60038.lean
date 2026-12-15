import P.ExistsBoundedAnnihilatorOfAeval_M30289

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.A
open Matrix Complex finite_scale_index.L
open W (theta_relation_ideal_1 BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients norm_leading_coeff_mul_le rebase_carrier)
open Z.PolynomialDifferentials_2 (real_matrix_cast_mul exists_matrix_transport)

section
variable {n : ℕ} {L L' : IntegralLieBracket n} {g g' h : transform_compatible n ℝ} {a a' : complex_coordinate_condition n ℝ} {m : a ∈ homogeneous_system_of_integral_extension L} {m' : a' ∈ homogeneous_system_of_integral_extension L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ finite_scale_index.prime_quotient_substitution_relations L' a')
include i b
lemma Is.bounded_relation_complexity_of_section_coordinate (r : differential_height_family_condition ⟨n, L, a, m⟩ h) : differential_height_family_condition ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (lie_isomorphism_of_finite_family r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.prime_quotient_substitution_relations b m (r.2 _ (i.symm.prime_quotient_substitution_relations (i.adjoin_generator_comparison b m m') m' hy))⟩
lemma Is.exists_generic_point_of_prime (r : h ∈ BoundedCentralizerWitness ⟨n, L, a, m⟩) : g * (h * g') ∈ BoundedCentralizerWitness ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.bounded_relation_complexity_of_section_coordinate b (connectedComponentIn_subset {g | differential_height_family_condition ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.weighted_monomial_mem : ∃ h₀ G G', differential_height_family_condition ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := exists_matrix_transport (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.matrix_evaluations_eq_on_domain], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.differentiable_germ_comp_matrix (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) {f : complex_coordinate_condition n ℝ → ℂ} (k : IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L', a', m'⟩ f) : IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.weighted_monomial_mem (m' := m') b
  simpa only [mulVec_mulVec] using j.integral_of_derivation_valuation_bounds (m := m) e (differentiable_on_chart_action matrix_reduction_of_auxiliary_bounds r k)
lemma Is.pull_differentiable_germ_iff (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (f : complex_coordinate_condition n ℝ → ℂ) : IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L', a', m'⟩ f ↔ IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.differentiable_germ_comp_matrix b matrix_reduction_of_auxiliary_bounds, fun k => by simpa only [i.symm.matrix_evaluations_eq_on_domain] using i.symm.differentiable_germ_comp_matrix (m := m') (i.adjoin_generator_comparison b m m') matrix_reduction_of_auxiliary_bounds k⟩
end

theorem trdeg_of_independent_coordinate_polynomials (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : monomial_parameter_count_condition := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.adjoin_generator_comparison b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.matrix_evaluations_eq_on_domain x, fun x _ => i.symm.matrix_evaluations_eq_on_domain x⟩ (fun x => i.prime_quotient_substitution_relations b m) fun x => i.symm.prime_quotient_substitution_relations b' m',
    i.quadratic_forms_eq_sum_embeddings, i.co, i.pull_differentiable_germ_iff b matrix_reduction_of_auxiliary_bounds, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.weighted_monomial_mem (m' := m') b
  have mG : ∀ x ∈ prime_quotient_substitution_relations L a, G *ᵥ x ∈ prime_quotient_substitution_relations L' a' := fun x => j.prime_quotient_substitution_relations (by rw [← e]; exact mem_connectedComponentIn m') m
  have exists_uniform_factorial_threshold : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have h_mem_1865 : ∀ h x, ad_intertwine_mul_vec ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = ad_intertwine_mul_vec ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous _ · _) (j.rational_local_data_map h)).trans (j.automorphy_factor_pow_ne_zero_and_continuous e _ x)
  have h_loc_3277 : ∀ y x, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous ⟨n, L', a', m'⟩ (exists_bounded_integer_kernel_generators _ (G *ᵥ y)) (G *ᵥ x) = IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous ⟨n, L, a, m⟩ (exists_bounded_integer_kernel_generators _ y) x := fun y x =>
    (congrArg (IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous _ · _) (j.exists_bounded_integer_kernel_generators e y)).trans (j.automorphy_factor_pow_ne_zero_and_continuous e _ x)
  have dyadic_quadratic_valuation_bound : (fun x => ad_intertwine_mul_vec ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ IsHypersurfacePresentation.affine_pullback_mem ⟨n, L, a, m⟩ := by
    have := h_mem_1865 (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact analytic_on_complex_ball.P.automorphy_factor_mem cn _
  have transfer_invariant_valuation_predicate : ∀ x ∈ prime_quotient_substitution_relations L a, ‖ad_intertwine_mul_vec ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * sum_100 ⟨n, L', a', m'⟩ (g *ᵥ x) = sum_100 ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [exists_uniform_factorial_threshold]; exact (parabolic_automorphism_fixed_vector r (mG x hx)).trans (congrArg norm (h_loc_3277 x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ prime_quotient_substitution_relations L a, ad_intertwine_mul_vec ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← transfer_invariant_valuation_predicate x hx, z]; simp)
  refine ⟨_, dyadic_quadratic_valuation_bound, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨transfer_invariant_valuation_predicate x hx, fun y hy => ?_⟩, fun h₁ h common_divisor_coordinates => ⟨?_, ?_, fun exists_residue_hom x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using analytic_on_complex_ball.P.differentiable_germ_div_pow (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ dyadic_quadratic_valuation_bound.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((transfer_invariant_valuation_predicate x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.prime_quotient_substitution_relations b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖ad_intertwine_mul_vec ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [exists_uniform_factorial_threshold, exists_uniform_factorial_threshold]
    exact (automorphy_factor_transform_1 r (mG x hx) (mG y hy)).trans (h_loc_3277 y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from common_divisor_coordinates, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from common_divisor_coordinates, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.bounded_relation_complexity_of_section_coordinate b' k, fun k => e1 ▸ i.bounded_relation_complexity_of_section_coordinate b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.exists_generic_point_of_prime b' k, fun k => e1 ▸ i.exists_generic_point_of_prime b k⟩
  have r1 := j.bounded_relation_complexity_of_section_coordinate (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.bounded_relation_complexity_of_section_coordinate b' exists_residue_hom)
  have t := automorphy_factor_mul_map_of_real r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.matrix_evaluations_eq_on_domain, ← real_matrix_cast_mul, ← mul_assoc G, h_mem_1865, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from common_divisor_coordinates, eg, mul_assoc, mul_assoc, j.e, mul_one, real_matrix_cast_mul] at t
  rw [exists_uniform_factorial_threshold]
  exact (automorphy_factor_mul_map_of_real r (mG x hx) _).symm.trans t

theorem mem_bounded_family_of_inverse_bound (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : zilber_pink_height_conjecture := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := exists_matrix_transport hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨continuous_nonzero_factor_kernel_generators x y, fun c => ?_, ?_, fun g a => automorphy_factor_transform_1 a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.pull_differentiable_germ_iff (g := 1) (g' := 1) (m := analytic_on_complex_ball.P.field_range_le_of_ratios_generate hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) matrix_reduction_of_auxiliary_bounds f
    simp only [one_mulVec] at this
    rw [local_function_measure_condition, ← rebase_carrier hy]
    exact this
  · have k := automorphy_factor_transform_1 r exists_bounded_polynomial_coefficients exists_bounded_polynomial_coefficients
    have k' := congrArg ofReal (parabolic_automorphism_fixed_vector r exists_bounded_polynomial_coefficients)
    rw [z, automorphy_factor_base_eq_one cn exists_bounded_polynomial_coefficients, mul_assoc, star_def, mul_conj'] at k
    rw [z, show sum_100 D D.y₀ = 1 from (congrArg norm (automorphy_factor_base_eq_one cn exists_bounded_polynomial_coefficients)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := automorphy_factor_transform_1 r (r'.2 x hx) exists_bounded_polynomial_coefficients
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, automorphy_factor_base_eq_one cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, deriv_div_sub_of_eigenvectors D y x = -((x - y) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, ad_mul_vec_self_1, sub_zero], ad_skew_adjoint, deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings, IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, ad_mul_vec_eq_neg_swap y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : differential_height_family_condition D (NormedSpace.exp (θ • ad D.L ℝ y)) := ad_smul_of_comm_ring θ y ▸ exp_ad_preserves_locus D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.complex_structure_intertwine y) := by
    rw [N.AnalyticContinuity_9.map_of_real_matrix_exp, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show block_mem_lie_algebra_iff _ = block_mem_lie_algebra_iff y by
    rw [complexify_mul_vec_1, c, exp_mul_vec_of_eigenvector (a := 0) (by rw [smul_mulVec, IsHypersurfacePresentation.complex_structure_intertwine, ad_mul_vec_self_1, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (lie_isomorphism_of_finite_family a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (exp_mul_vec_of_eigenvector ?_)
  rw [smul_mulVec, show D.complex_structure_intertwine y *ᵥ D.co y x = _ from N.AnalyticDerivatives.eigenvalue_neg_i_of_fixed_vector (N.AnalyticDerivatives.mem_of_coordinate_extension hy) (((hypersurface_analytic_matrix_condition D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end finite_scale_index.polynomial_differentiation_condition_1.A
