import P.AdjointOrbitApproximation_M06423
import P.AnalyticRealEstimate_M06464
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.HomIntertwinesAd_M13423
import P.ProjectionEqOfBracketEqZero_M79434

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.A
open Matrix Complex finite_scale_index.L
open W (theta_relation_ideal_1 BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (coefficient_bound_of_algebraic_independence exists_computable_bound E exists_bounded_polynomial_coefficients norm_leading_coeff_mul_le rebase_carrier)
open Z.PolynomialDifferentials_2 (real_matrix_cast_mul map_of_real_mul_eq_one product_automorphism_of_real_1 real_pair_transform_of_mul_vec finite_family_condition_mul exists_matrix_transport)

section
variable {n : ℕ} {L L' : IntegralLieBracket n} {g g' : transform_compatible n ℝ} {a a' x : complex_coordinate_condition n ℝ} {m : a ∈ homogeneous_system_of_integral_extension L} {m' : a' ∈ homogeneous_system_of_integral_extension L'}
structure Is (L L' : IntegralLieBracket n) (g g' : transform_compatible n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.matrix_evaluations_eq_on_domain (x : complex_coordinate_condition n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : complex_coordinate_condition n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : IntegralLieBracket n} {k k' : transform_compatible n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.prime_quotient_substitution_relations (h : g *ᵥ a ∈ prime_quotient_substitution_relations L' a') (m : a ∈ homogeneous_system_of_integral_extension L) (k : x ∈ prime_quotient_substitution_relations L a) : g *ᵥ x ∈ prime_quotient_substitution_relations L' a' := by
  rw [finite_scale_index.prime_quotient_substitution_relations, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact mem_homogeneous_system_of_extension i.e' i.symm.h ((i.matrix_evaluations_eq_on_domain z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.adjoin_generator_comparison (h : g *ᵥ a ∈ finite_scale_index.prime_quotient_substitution_relations L' a') (m : a ∈ homogeneous_system_of_integral_extension L) (m' : a' ∈ homogeneous_system_of_integral_extension L') : g' *ᵥ a' ∈ finite_scale_index.prime_quotient_substitution_relations L a :=
  i.symm.prime_quotient_substitution_relations (a := g *ᵥ a) (by rw [i.matrix_evaluations_eq_on_domain]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.scaled_mul_mem_filtration : gᵀ * scaled_mul_mem_filtration L' ℝ * g = scaled_mul_mem_filtration L ℝ := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.quadratic_forms_eq_sum_embeddings (y v : complex_coordinate_condition n ℝ) : quadratic_forms_eq_sum_embeddings ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = quadratic_forms_eq_sum_embeddings ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings IsHypersurfacePresentation.exists_exponential_summability
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.scaled_mul_mem_filtration]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.aeval_tower_eq_eval_map : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.exists_alg_equiv_of_fixed_values : transform_compatible n ℂ →ₐ[ℂ] transform_compatible n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.aeval_tower_eq_eval_map]
  map_mul' M N := by simp only [mul_assoc, analytic_on_complex_ball.P.mul_assoc_of_mul_eq i.symm.aeval_tower_eq_eval_map, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.aeval_tower_eq_eval_map]
lemma Is.lie_target_unique (M : transform_compatible n ℂ) : i.exists_alg_equiv_of_fixed_values M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.commute_complexification_mul_vec (M : transform_compatible n ℂ) (v : complex_coordinate_condition n ℂ) : i.exists_alg_equiv_of_fixed_values M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.lie_target_unique, mul_assoc, i.symm.aeval_tower_eq_eval_map, mul_one]
lemma Is.det_subspace_image (M : transform_compatible n ℂ) : (i.exists_alg_equiv_of_fixed_values M).det = M.det := by
  rw [i.lie_target_unique, det_mul_comm, ← mul_assoc, i.symm.aeval_tower_eq_eval_map, one_mul]
lemma Is.conjugation_eq_of_commute (M : transform_compatible n ℂ) : (i.exists_alg_equiv_of_fixed_values M)⁻¹ = i.exists_alg_equiv_of_fixed_values M⁻¹ := by
  rw [i.lie_target_unique, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.aeval_tower_eq_eval_map, inv_eq_left_inv i.aeval_tower_eq_eval_map, i.lie_target_unique, mul_assoc]
lemma Is.rational_local_data_map (h : transform_compatible n ℝ) : (g * h * g').map ofReal = i.exists_alg_equiv_of_fixed_values (h.map ofReal) := by
  rw [i.lie_target_unique]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.matrix_relation_combine (Z : complex_coordinate_condition n ℂ) : finite_scale_index.ad L' ℂ (g.map ofReal *ᵥ Z) = i.exists_alg_equiv_of_fixed_values (finite_scale_index.ad L ℂ Z) := by
  have r : ∀ x, finite_scale_index.ad L' ℂ (g.map ofReal *ᵥ block_mem_lie_algebra_iff x) = i.exists_alg_equiv_of_fixed_values (finite_scale_index.ad L ℂ (block_mem_lie_algebra_iff x)) := fun x => by
    rw [← complexify_mul_vec_1, ad_complexification, ad_complexification, i.ad, i.rational_local_data_map]
  rw [show Z = block_mem_lie_algebra_iff (fun j => (Z j).re) + I • block_mem_lie_algebra_iff fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, r, r,
    map_add, map_smul]
lemma Is.pm (y : complex_coordinate_condition n ℝ) : IsHypersurfacePresentation.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.exists_alg_equiv_of_fixed_values (IsHypersurfacePresentation.pm ⟨n, L, a, m⟩ y) := by
  simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, complexify_mul_vec_1, i.matrix_relation_combine, map_smul, map_sub, map_pow]
lemma Is.exi_101 (y : complex_coordinate_condition n ℝ) : IsHypersurfacePresentation.exi_101 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.exists_alg_equiv_of_fixed_values (IsHypersurfacePresentation.exi_101 ⟨n, L, a, m⟩ y) := by
  simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, complexify_mul_vec_1, i.matrix_relation_combine, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : complex_coordinate_condition n ℂ) : IsHypersurfacePresentation.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.exists_alg_equiv_of_fixed_values (IsHypersurfacePresentation.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [IsHypersurfacePresentation.e2, i.matrix_relation_combine, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : complex_coordinate_condition n ℝ) : IsHypersurfacePresentation.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ IsHypersurfacePresentation.co ⟨n, L, a, m⟩ y x := by
  unfold IsHypersurfacePresentation.co
  rw [i.pm (m := m), i.pm (m := m), complexify_mul_vec_1, i.commute_complexification_mul_vec, ← map_one i.exists_alg_equiv_of_fixed_values, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.conjugation_eq_of_commute, i.commute_complexification_mul_vec, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.automorphy_factor_pow_ne_zero_and_continuous (M : transform_compatible n ℂ) (x : complex_coordinate_condition n ℝ) : IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous ⟨n, L', a', m'⟩ (i.exists_alg_equiv_of_fixed_values M) (g *ᵥ x) = IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous ⟨n, L, a, m⟩ M x := by
  subst b
  unfold IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
  rw [i.co (m := m), i.e2 (m := m), i.exi_101 (m := m), ← map_one i.exists_alg_equiv_of_fixed_values, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.det_subspace_image,
    map_one]
lemma Is.exists_bounded_integer_kernel_generators (y : complex_coordinate_condition n ℝ) : exists_bounded_integer_kernel_generators ⟨n, L', a', m'⟩ (g *ᵥ y) = i.exists_alg_equiv_of_fixed_values (exists_bounded_integer_kernel_generators ⟨n, L, a, m⟩ y) := by
  subst b
  unfold analytic_on_complex_ball.exists_bounded_integer_kernel_generators
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => IsHypersurfacePresentation.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.integral_of_derivation_valuation_bounds {f : complex_coordinate_condition n ℝ → ℂ} (h : IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L', a', m'⟩ f) : IsHypersurfacePresentation.DifferentiablePointGerm ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.prime_quotient_substitution_relations (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : IsHypersurfacePresentation} {g g' : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ} {f : complex_coordinate_condition D.n ℝ → ℂ}
lemma lie_isomorphism_of_finite_family (a : differential_height_family_condition D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma differentiable_on_chart_action (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (a : differential_height_family_condition D g) (h : D.DifferentiablePointGerm f) : D.DifferentiablePointGerm fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  rw [analytic_on_complex_ball.P.pull_differentiable_germ_iff c] at h ⊢
  have k := fun v wed_100 => c.bij.2 _ (a.2 _ (c.bij.1 v wed_100).1)
  exact (h.comp (fun v wed_100 => (Z.PolynomialDifferentials_2.analytic_at_transformed_coordinate c a wed_100).differentiableAt.differentiableWithinAt) fun v wed_100 => (k v wed_100).1).congr
    fun v wed_100 => congrArg f (k v wed_100).2.1.symm
lemma coefficient_transform_left_inverse (M : transform_compatible D.n ℂ) : coefficient_bound_of_algebraic_independence D (coefficient_bound_of_algebraic_independence D M) = M := by
  have k : (scaled_mul_mem_filtration D.L ℂ)ᴴ = scaled_mul_mem_filtration D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun scaled_mul_mem_filtration_transpose i) j)
  simp only [coefficient_bound_of_algebraic_independence, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ analytic_on_complex_ball.P.det_is_unit_1, mul_one, nonsing_inv_mul_cancel_left _ _ analytic_on_complex_ball.P.det_is_unit_1]
lemma continuous_nonzero_factor_matrix_product (M : transform_compatible D.n ℂ) (x y : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous (coefficient_bound_of_algebraic_independence D (E D y) * coefficient_bound_of_algebraic_independence D M) x = star (D.automorphy_factor_pow_ne_zero_and_continuous (coefficient_bound_of_algebraic_independence D (E D x) * M) y) := by
  have d : ∀ M, (coefficient_bound_of_algebraic_independence D M).det = star M.det := fun M => by
    rw [coefficient_bound_of_algebraic_independence, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ analytic_on_complex_ball.P.det_is_unit_1, mul_one, det_conjTranspose]
  rw [analytic_on_complex_ball.P.automorphy_factor_eq_det, analytic_on_complex_ball.P.automorphy_factor_eq_det, ← d]
  simp only [exists_computable_bound, sub_eq_add_neg, analytic_on_complex_ball.P.total_degree_add_le_of_le, analytic_on_complex_ball.P.total_degree_mul_le_of_add_le, analytic_on_complex_ball.P.coefficient_transform_neg, analytic_on_complex_ball.P.singleton_weight_matrix_equals_diagonal, analytic_on_complex_ball.P.involution_fixes_annihilator, mul_assoc, coefficient_transform_left_inverse]
lemma kernel_generators_eq_transform (y : complex_coordinate_condition D.n ℝ) : exists_bounded_integer_kernel_generators D y = coefficient_bound_of_algebraic_independence D (E D y) := (analytic_on_complex_ball.P.involution_second_embedding _).symm
lemma continuous_nonzero_factor_kernel_generators (x y : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x = star (D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y) := by
  simpa only [analytic_on_complex_ball.P.singleton_weight_matrix_equals_diagonal, mul_one, kernel_generators_eq_transform] using continuous_nonzero_factor_matrix_product 1 x y
lemma automorphy_factor_mul_map_of_real (a : differential_height_family_condition D g) (hx : x ∈ D.X) (M : transform_compatible D.n ℂ) : D.automorphy_factor_pow_ne_zero_and_continuous (M * g.map ofReal) x = D.automorphy_factor_pow_ne_zero_and_continuous M (g *ᵥ x) * ad_intertwine_mul_vec D g x :=
  analytic_on_complex_ball.P.automorphy_factor_cocycle hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hx (product_automorphism_of_real_1 a.1) (real_pair_transform_of_mul_vec a hx) M
lemma automorphy_factor_transform_1 (a : differential_height_family_condition D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D (g *ᵥ y)) (g *ᵥ x) * ad_intertwine_mul_vec D g x * star (ad_intertwine_mul_vec D g y) = D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x := by
  have e : coefficient_bound_of_algebraic_independence D (g.map ofReal) * g.map ofReal = 1 := by
    rw [coefficient_bound_of_algebraic_independence, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.AnalyticDerivatives.automorphism_preserves_form (product_automorphism_of_real_1 a.1), nonsing_inv_mul _ analytic_on_complex_ball.P.det_is_unit_1]
  rw [← mul_one (exists_bounded_integer_kernel_generators D y), ← e, ← mul_assoc, automorphy_factor_mul_map_of_real a hx, kernel_generators_eq_transform y, continuous_nonzero_factor_matrix_product, automorphy_factor_mul_map_of_real a hy, ← kernel_generators_eq_transform, star_mul', ← continuous_nonzero_factor_kernel_generators, mul_right_comm]
lemma automorphy_factor_base_eq_one (cn : smooth_continuity_condition_2) (hx : x ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D D.y₀) x = 1 := by
  rw [exists_bounded_integer_kernel_generators, analytic_on_complex_ball.Y.eq_zero_of_recursive_divisibility, star_zero, neg_zero, analytic_on_complex_ball.Y.e_two_zero, analytic_on_complex_ball.P.automorphy_factor_one cn hx]
lemma parabolic_automorphism_fixed_vector (a : differential_height_family_condition D g) (hx : x ∈ D.X) : ‖ad_intertwine_mul_vec D g x‖ ^ 2 * sum_100 D (g *ᵥ x) = sum_100 D x := by
  rw [analytic_on_complex_ball.sum_100, analytic_on_complex_ball.sum_100, ← automorphy_factor_transform_1 a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma exp_mul_vec_of_eigenvector {n : ℕ} {M : transform_compatible n ℂ} {v : complex_coordinate_condition n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end finite_scale_index.polynomial_differentiation_condition_1.A
