import P.EvalAppendRenameRight_M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix Complex finite_scale_index finite_scale_index.L Set
open is_admissible_matrix (exists_nonzero_twisted_power_sum)
variable {n m k : ℕ} {D : ApproximateRootTranslations n} {y y₀ v : complex_coordinate_condition n ℝ} {s u ξ ν μ : complex_coordinate_condition n ℂ}

theorem differentiable_at_of_commutes_with_i {M N : transform_compatible n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : exists_nonzero_twisted_power_sum M *ᵥ u = exists_nonzero_twisted_power_sum N *ᵥ u := by
  rw [complex_block_decomposition u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, block_mul_vec, block_mul_vec, block_mul_vec, block_mul_vec, h _ (comp_real_linear_mem _ q), h _ (comp_real_linear_mem _ q)]
theorem linear_map_of_spanning_kernel (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [complex_block_decomposition u, h, h, complexification_zero]; simp
theorem ad_auxiliary_element_apply (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, ad_sub_1, ad_smul_of_comm_ring, ad_smul_of_comm_ring, sub_mulVec, smul_mulVec, smul_mulVec, ← W, mem_weight_space_iff.1 q, smul_smul]
theorem projections_preserve_neg_eigenspace {x : complex_coordinate_condition n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ local_matrix_subgroup D ℂ *ᵥ ξ = -(local_matrix_subgroup D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ ξ = -(scaled_corrections_mem_valuation_subring D ℂ *ᵥ ξ) := by
  have := exists_uniform_witnesses (D := D) x ξ
  simp only [e, zero_grade_matrix_actions h, ad_zero_2, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem ad_cube_eq_zero_of_neg_weight (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * algebra_transform_2 (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (eventually_plane_integral_estimate c (by rw [← ad_mul_vec_eq_commutator, e, ad_neg_2])).imp_right And.right
theorem differential_height_reduction (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : algebra_transform_2 (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := ad_mul_vec_eq_commutator (L := D.L) μ ν
  rw [e] at k
  have := (eventually_plane_integral_estimate (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [algebra_transform_1, neg_mul_neg, neg_add_eq_sub] at this
theorem quadratic_embedding_action (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : SurjectiveParabolicLieEndomorphism D.L (e2 D s * e2 D (block_mem_lie_algebra_iff v)) ∧
    e2 D s * e2 D (block_mem_lie_algebra_iff v) * (e2 D (-block_mem_lie_algebra_iff v) * e2 D (-s)) = 1 ∧ twisted_mul_iterate D y v s = (e2 D s * e2 D (block_mem_lie_algebra_iff v)) *ᵥ m₀ D y :=
  have a := truncated_exp_automorphism_and_inverse (growth_of_negative_imaginary_weight hs)
  have b := truncated_exp_automorphism_and_inverse (growth_of_negative_imaginary_weight (phase_coefficient_condition wed_100))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (block_mem_lie_algebra_iff v)), b.2, one_mul, a.2], by rw [iterate_eq_adjoint_product, truncated_exp_eq_one_add_ad hs, mulVec_mulVec]⟩
section
variable (h : PrincipalPartBasis D y)
include h
theorem base_matrix_mem_group : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (phase_coefficient_condition (k := 0) h.1)) (Submodule.smul_mem _ _ wei_121)
theorem box_divisibility_of_separation (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := differentiable_at_of_commutes_with_i (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [real_matrix_map_mul, complexify_ad, ← mulVec_mulVec, show exists_nonzero_twisted_power_sum ((-4⁻¹ : ℝ) • 1 : transform_compatible n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [exists_nonzero_twisted_power_sum, e], smul_mulVec, one_mulVec] at this
  rw [ad_auxiliary_element_apply (ad_mul_vec_mem (base_matrix_mem_group h) q), ad_auxiliary_element_apply q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem is_term_grouped_coefficients (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [ad_auxiliary_element_apply q, refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ q, refinement_vanishes_on_domain h]; simp
theorem ad_tripotent : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := matrix_ext_of_eval_eq fun u => by
  have a := phase_coefficient_condition (k := 0) h.1
  have := differentiable_at_of_commutes_with_i (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, ad_neg_2, neg_mulVec]) (local_matrix_mul_vec_mem u)
  rw [real_matrix_map_mul, real_matrix_map_mul, complexify_ad, complexify_ad, complexify_vector_neg, ad_neg_2, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← exists_approx_of_decomposition_invariant (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, box_divisibility_of_separation h (supported_monomial_degree_bound u), is_term_grouped_coefficients h (dot_product_singleton_words u), mulVec_neg, neg_neg, ad_auxiliary_element_apply (local_matrix_mul_vec_mem u), ad_auxiliary_element_apply (ad_mul_vec_mem a (local_matrix_mul_vec_mem u)),
    ad_auxiliary_element_apply (ad_mul_vec_mem a (ad_mul_vec_mem a (local_matrix_mul_vec_mem u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem adjoint_transform_neg (q : u ∈ G D ℂ 1) : algebra_transform_2 (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec, box_divisibility_of_separation h q]; module
theorem adjoint_block_left_inverse (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ block_mem_lie_algebra_iff v) = v := by
  rw [ad_auxiliary_element_apply (phase_coefficient_condition q), adjoint_block_action]; funext i; simp [block_mem_lie_algebra_iff]
end
theorem eventually_cubic_difference_relation (h : μ ∈ homogeneous_system_of_integral_extension D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, wed_100, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := quadratic_embedding_action (y := y) wed_100 hs
  have b' := mul_eq_one_comm.1 b
  have := ad_tripotent h
  rw [← twisted_mul_iterate, c, a.adjoint_matrix_eq b]
  generalize e2 D s * e2 D (block_mem_lie_algebra_iff v) = g, e2 D (-block_mem_lie_algebra_iff v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def PeriodUniformization (D : ApproximateRootTranslations n) (μ₀ ξ μ : complex_coordinate_condition n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem PeriodUniformization.map {μ₀ : complex_coordinate_condition n ℂ} {g : transform_compatible n ℂ} (t : PeriodUniformization D μ₀ ξ μ) (a : SurjectiveParabolicLieEndomorphism D.L g) : PeriodUniformization D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [PeriodUniformization, ← mulVec_add, ← mulVec_sub, ← a.exists_integral_commutator_expansion, t]
section
variable (h₀ : PrincipalPartBasis D y₀) (h : PrincipalPartBasis D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : PeriodUniformization D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem adjoint_mem_and_neg_eigenvalue (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (ad_cube_eq_zero_of_neg_weight (ad_tripotent h₀) e).1
  have b := congrArg (· *ᵥ u) (differential_height_reduction (ad_tripotent h) t)
  have k := add_mem (base_matrix_mem_group h₀) x0
  simp only [← mulVec_mulVec, adjoint_transform_neg h₀ q, adjoint_transform_neg h (ad_mul_vec_mem (sub_mem (base_matrix_mem_group h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [ad_sub_1, sub_mulVec, mulVec_sub, box_divisibility_of_separation h q, sub_eq_zero] at b
  rw [ad_mul_vec_eq_neg_swap u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (ad_mul_vec_mem k q), by rw [ad_add_3, add_mulVec, mulVec_add, box_divisibility_of_separation h₀ q, exists_section_derivative_matrix _ ξ, e, a, ad_neg_2, neg_mulVec]; abel, rfl⟩
theorem adjoint_matrix_mul_vec_1 {χ : complex_coordinate_condition n ℝ} (p₀ : GeneratedDegreeBound D y₀ χ) (p : GeneratedDegreeBound D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (block_mem_lie_algebra_iff (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have wed_100 := comp_real_linear_mem ((-2 : ℝ) • reLm) (ad_mul_vec_mem (base_matrix_mem_group h) q)
  have r := adjoint_block_left_inverse h wed_100
  obtain ⟨a, b, c⟩ := adjoint_mem_and_neg_eigenvalue h₀ h x0 e t (phase_coefficient_condition wed_100)
  rw [← c] at r
  generalize ad D.L ℂ (block_mem_lie_algebra_iff _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := ad_mul_vec_mem (base_matrix_mem_group h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := box_divisibility_of_separation h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have spe_100 := adjoint_block_left_inverse h (comp_real_linear_mem imLm d')
    rw [complex_block_decomposition x, e2, complexification_zero, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at spe_100
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun spe_100 i; simp [block_mem_lie_algebra_iff] at this ⊢; linarith, complexification_zero, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [ad_auxiliary_element_apply d] at z z'
  have determinant_product_equations_of_fintype : exists_nonzero_twisted_power_sum (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← ad_add_3, complexify_ad, show block_mem_lie_algebra_iff (y₀ + y) = block_mem_lie_algebra_iff y₀ + block_mem_lie_algebra_iff y from map_add (complexify_coordinates n) _ _, ad_add_3, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (linear_map_of_spanning_kernel fun φ => by_contra fun c => (add_pos (p₀ _ (comp_real_linear_mem φ d) c) (p _ (comp_real_linear_mem φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← map_lift_mul_vec_1 φ (_ + _), determinant_product_equations_of_fintype, show φ ∘ (0 : complex_coordinate_condition n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem adjoint_translation_formula (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ (m₀ D y₀ + ξ) = u) :
    PeriodUniformization D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ u)) (twisted_mul_iterate D y v s) := by
  obtain ⟨a, -, c⟩ := quadratic_embedding_action (y := y) wed_100 hs
  have q := f ▸ (adjoint_mem_and_neg_eigenvalue h₀ h x0 e t (phase_coefficient_condition wed_100)).1
  have z : exists_ring_maps_with_nilpotent_images D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, functional_vanishes_on_bracket]
  have := t.map a
  rw [PeriodUniformization, ← c, ← mulVec_add] at this
  rw [PeriodUniformization, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (block_mem_lie_algebra_iff v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [truncated_exp_eq_one_add_ad hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, adjoint_mul_vec_zero hs q,
    ad_mul_vec_eq_zero_of_grade_two hs (bracket_mem_second_step (phase_coefficient_condition wed_100) q), ad_mul_vec_eq_neg_swap s ξ, ad_mul_vec_eq_neg_swap s (m₀ D y₀), is_term_grouped_coefficients h₀ hs, refinement_smul_identity (nhds_within_eq_of_generation_bounds h) ξ hs, z]
  module
end
end ArithmeticMatrix.S
