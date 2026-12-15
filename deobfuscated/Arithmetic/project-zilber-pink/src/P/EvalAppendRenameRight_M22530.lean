import P.ExistsBoundedEliminantOfInvariantFamil_M74086

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix Complex finite_scale_index finite_scale_index.L Set
open is_admissible_matrix (exists_nonzero_twisted_power_sum)
open NormedSpace (exp)
variable {n k : ℕ} {D : ApproximateRootTranslations n} {y y₀ v v' v₀ t Y : complex_coordinate_condition n ℝ} {s s' s₀ μ μ₀ : complex_coordinate_condition n ℂ} {a a' b : transform_compatible n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : complex_coordinate_condition n R}
theorem linear_maps_eq_on_weight_spaces {M N : transform_compatible n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := matrix_ext_of_eval_eq fun u => by
  rw [← exists_approx_of_decomposition_invariant (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (local_matrix_mul_vec_mem u), h _ _ (supported_monomial_degree_bound u), h _ _ (dot_product_singleton_words u)]
theorem growth_of_negative_imaginary_weight (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := linear_maps_eq_on_weight_spaces (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact specialize_at_vanishing_parameter (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact ad_mem_add_grade h (ad_mem_add_grade h (ad_mem_add_grade h m)))
theorem linear_combination_mul_eq_zero (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := linear_maps_eq_on_weight_spaces (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact specialize_at_vanishing_parameter (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact ad_mem_add_grade h (ad_mem_add_grade h' m))
theorem ad_mul_vec_mem (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using ad_mem_add_grade h h'
theorem bracket_mem_second_step (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := ad_mem_add_grade (j := 1) (k := 1) h h'
theorem form_mul_vec_eq_zero (h : x ∈ G D R (k + 1)) : scaled_mul_mem_filtration D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (exists_parity_witness (D := D) (R := R))
  simp only [← mulVec_mulVec, mem_weight_space_iff.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem block_mul_vec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : complex_coordinate_condition n ℝ) : exists_nonzero_twisted_power_sum A *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (A *ᵥ x) := (complexify_mul_vec_1 A x).symm
theorem complexify_ad (x : complex_coordinate_condition n ℝ) : exists_nonzero_twisted_power_sum (ad D.L ℝ x) = ad D.L ℂ (block_mem_lie_algebra_iff x) := (ad_complexification x).symm
theorem adjoint_block_action (x u : complex_coordinate_condition n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ block_mem_lie_algebra_iff u = block_mem_lie_algebra_iff (ad D.L ℝ x *ᵥ u) := by rw [← complexify_ad, block_mul_vec]
theorem complexify_weight_vector : block_mem_lie_algebra_iff (derivation_valuation_bound_mono ℝ D.w) = derivation_valuation_bound_mono ℂ D.w := map_derivation_bound_1 ofRealHom _
theorem twisted_power_sum_one : exists_nonzero_twisted_power_sum (1 : transform_compatible n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem map_lift_mul_vec_1 {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : complex_coordinate_condition n ℂ) : f ∘ (exists_nonzero_twisted_power_sum A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [exists_nonzero_twisted_power_sum, mulVec, dotProduct, ← real_smul]
theorem comp_real_linear_mem (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [mem_weight_space_iff, ← map_lift_mul_vec_1, show exists_nonzero_twisted_power_sum (W D ℝ) = W D ℂ from map_weight_matrix ofRealHom, mem_weight_space_iff.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem complex_block_decomposition (x : complex_coordinate_condition n ℂ) : x = block_mem_lie_algebra_iff (reLm ∘ x) + I • block_mem_lie_algebra_iff (imLm ∘ x) := funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]
theorem lie_automorphism_iff_lift : SurjectiveParabolicLieEndomorphism D.L a ↔ SurjectiveParabolicLieEndomorphism D.L (exists_nonzero_twisted_power_sum a) := ⟨fun h x => by
    have : ∀ u, exists_nonzero_twisted_power_sum a * ad D.L ℂ (block_mem_lie_algebra_iff u) = ad D.L ℂ (exists_nonzero_twisted_power_sum a *ᵥ block_mem_lie_algebra_iff u) * exists_nonzero_twisted_power_sum a := fun u => by rw [block_mul_vec, ← complexify_ad, ← complexify_ad, ← real_matrix_map_mul, h, real_matrix_map_mul]
    rw [complex_block_decomposition x, mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => matrix_eq_of_twisted_sums (by rw [real_matrix_map_mul, real_matrix_map_mul, complexify_ad, complexify_ad, h, block_mul_vec])⟩
theorem exists_cartan_fixed_pointwise (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : exists_nonzero_twisted_power_sum a *ᵥ s = s := by
  rw [complex_block_decomposition s, mulVec_add, mulVec_smul, block_mul_vec, block_mul_vec, f _ (comp_real_linear_mem _ h), f _ (comp_real_linear_mem _ h)]
def eval_append_rename_right (D : ApproximateRootTranslations n) (v : complex_coordinate_condition n ℝ) : transform_compatible n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem translation_eq_exponential (v : complex_coordinate_condition n ℝ) : exists_nonzero_twisted_power_sum (eval_append_rename_right D v) = e2 D (block_mem_lie_algebra_iff v) := by
  change ofRealHom.mapMatrix _ = _
  rw [eval_append_rename_right, map_add, map_add, map_one, map_matrix_half_smul, map_pow, e2, ad_complexification]; rfl
theorem truncated_exp_automorphism_and_inverse (h : ad D.L ℂ s ^ 3 = 0) : SurjectiveParabolicLieEndomorphism D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨parabolic_automorphism_of_ad h, by rw [e2, e2, ad_neg_2]; exact scaled_matrix_mul_neg_eq_one h⟩
theorem complexify_vector_neg (v : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (-v) = -block_mem_lie_algebra_iff v := map_neg (complexify_coordinates n) v
theorem complexification_zero : block_mem_lie_algebra_iff (0 : complex_coordinate_condition n ℝ) = 0 := map_zero (complexify_coordinates n)
theorem translation_inverse_and_fixed_vectors (h : v ∈ G D ℝ (k + 1)) : SurjectiveParabolicLieEndomorphism D.L (eval_append_rename_right D v) ∧ eval_append_rename_right D v * eval_append_rename_right D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, eval_append_rename_right D v *ᵥ s = s :=
  ⟨lie_automorphism_iff_lift.2 (translation_eq_exponential (D := D) v ▸ (truncated_exp_automorphism_and_inverse (growth_of_negative_imaginary_weight (phase_coefficient_condition h))).1), matrix_eq_of_twisted_sums (by rw [real_matrix_map_mul, translation_eq_exponential, translation_eq_exponential, complexify_vector_neg, (truncated_exp_automorphism_and_inverse (growth_of_negative_imaginary_weight (phase_coefficient_condition h))).2, twisted_power_sum_one]),
    fun s m => by simp [eval_append_rename_right, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, specialize_at_vanishing_parameter (show _ ∈ G D ℝ (k + 3) from ad_mem_add_grade (k := 2) h m)]⟩
theorem truncated_exp_eq_one_add_ad (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, linear_combination_mul_eq_zero h h, smul_zero, add_zero]
def m₀ (D : ApproximateRootTranslations n) (y : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℂ := -I • block_mem_lie_algebra_iff y - (2 : ℂ)⁻¹ • derivation_valuation_bound_mono ℂ D.w
theorem iterate_eq_adjoint_product (y v : complex_coordinate_condition n ℝ) (s : complex_coordinate_condition n ℂ) : twisted_mul_iterate D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (block_mem_lie_algebra_iff v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← translation_eq_exponential]
  exact congrArg (((1 + ad D.L ℂ s) * exists_nonzero_twisted_power_sum (eval_append_rename_right D v)) *ᵥ ·) (funext fun i => by simp [m₀, block_mem_lie_algebra_iff, derivation_valuation_bound_mono, div_eq_inv_mul])
theorem adjoint_action_expansion (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : twisted_mul_iterate D y v s = m₀ D y + (I • ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v + (2 : ℂ)⁻¹ • block_mem_lie_algebra_iff v) +
    ((I / 2) • ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff v + s) := by
  obtain ⟨a, b, c⟩ := iterate_mul_ad_formula h wed_100 hs
  rw [m₀, ← a, ← b, ← c, exists_approx_of_decomposition_invariant]
theorem twisted_mul_iterate_zero (h : PrincipalPartBasis D y) (hs : s ∈ G D ℂ 2) : twisted_mul_iterate D y 0 s = m₀ D y + s := by simp [adjoint_action_expansion h (zero_mem _) hs, complexification_zero]
theorem ad_translate_twisted_mul_iterate (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ twisted_mul_iterate D y v s = twisted_mul_iterate D y v (s' + s) := by
  rw [iterate_eq_adjoint_product, iterate_eq_adjoint_product, mulVec_mulVec, add_mul, mul_add, mul_add, linear_combination_mul_eq_zero hs' hs, ad_add_3]
  congr 1; noncomm_ring
theorem principal_coordinate_add (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (block_mem_lie_algebra_iff v') *ᵥ twisted_mul_iterate D y v s = twisted_mul_iterate D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (block_mem_lie_algebra_iff v') *ᵥ block_mem_lie_algebra_iff v) := by
  have a := phase_coefficient_condition (k := 0) h.1
  have b := phase_coefficient_condition wed_100
  have c := phase_coefficient_condition hv'
  have j := (exists_section_derivative_matrix _ _ _).symm.trans (refinement_smul_identity (nhds_within_eq_of_generation_bounds h) (block_mem_lie_algebra_iff y) (bracket_mem_second_step c b))
  rw [refinement_vanishes_on_domain h, ad_mul_vec_eq_neg_swap (_ *ᵥ _)] at j
  rw [adjoint_action_expansion h wed_100 hs, adjoint_action_expansion h (add_mem hv' wed_100) (add_mem hs (Submodule.smul_mem _ _ (bracket_mem_second_step c b))), show block_mem_lie_algebra_iff (v' + v) = block_mem_lie_algebra_iff v' + block_mem_lie_algebra_iff v from
    map_add (complexify_coordinates n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, adjoint_weight_vector c,
    ad_mul_vec_eq_neg_swap (block_mem_lie_algebra_iff v') (block_mem_lie_algebra_iff y), ad_mul_vec_self_1, ad_add_3, ad_mul_vec_eq_zero_2 c hs, ad_mul_vec_eq_zero_2 c (bracket_mem_second_step b (ad_mul_vec_mem a b)), ad_mul_vec_eq_zero_2 c (bracket_mem_second_step c (ad_mul_vec_mem a b)), ad_mul_vec_eq_zero_2 c (bracket_mem_second_step c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem mul_vec_twisted_iterate (ha : SurjectiveParabolicLieEndomorphism D.L a) (w : a *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    exists_nonzero_twisted_power_sum a *ᵥ twisted_mul_iterate D y v s = twisted_mul_iterate D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [iterate_eq_adjoint_product, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (exists_nonzero_twisted_power_sum a), mulVec_sub (exists_nonzero_twisted_power_sum a),
    mulVec_smul (exists_nonzero_twisted_power_sum a), (lie_automorphism_iff_lift.1 ha).exists_integral_commutator_expansion, ← complexify_weight_vector, block_mul_vec, w, exists_cartan_fixed_pointwise f hs]
theorem product_automorphism_of_fixed_vectors (ha : SurjectiveParabolicLieEndomorphism D.L a) (w : a *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [mem_weight_space_iff, ← mulVec_smul, ← mem_weight_space_iff.1 m, W, ha.exists_integral_commutator_expansion, w]
theorem real_matrix_condition_of_preservation (ha : SurjectiveParabolicLieEndomorphism D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, exists_nonzero_twisted_power_sum a *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀)
    (m' : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, exists_nonzero_twisted_power_sum a' *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀) : real_matrix_condition D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show exists_nonzero_twisted_power_sum a *ᵥ _ = μ by rw [mulVec_mulVec, ← real_matrix_map_mul, e, twisted_power_sum_one, one_mulVec]⟩⟩
theorem transform_mem_substitution_relations (h : real_matrix_condition D μ₀ a) (m : μ ∈ prime_quotient_substitution_relations D μ₀) : exists_nonzero_twisted_power_sum a *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem product_automorphism_inv (h : real_matrix_condition D μ₀ a) : real_matrix_condition D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine real_matrix_condition_of_preservation (SurjectiveParabolicLieEndomorphism.exi_104 h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => transform_mem_substitution_relations h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change exists_nonzero_twisted_power_sum _ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← real_matrix_map_mul, e, twisted_power_sum_one, one_mulVec]
theorem matrix_condition_mul_1 (h : real_matrix_condition D μ₀ a) (h' : real_matrix_condition D μ₀ b) : real_matrix_condition D μ₀ (a * b) :=
  real_matrix_condition_of_preservation (a' := b⁻¹ * a⁻¹) (SurjectiveParabolicLieEndomorphism.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [real_matrix_map_mul, ← mulVec_mulVec]; exact transform_mem_substitution_relations h (transform_mem_substitution_relations h' q))
    fun μ q => by rw [real_matrix_map_mul, ← mulVec_mulVec]; exact transform_mem_substitution_relations (product_automorphism_inv h') (transform_mem_substitution_relations (product_automorphism_inv h) q)
theorem identity_product_field_automorphism : real_matrix_condition D μ₀ 1 :=
  real_matrix_condition_of_preservation (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [twisted_power_sum_one]) (by simp [twisted_power_sum_one])
theorem exists_exponential_fixing_level (w : iterated_twisted_derivation D) (pol_105 : Y ∈ G D ℝ 0) (AnalyticPolynomials_1 : exists_ring_maps_with_nilpotent_images D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨exp_mul_vec_of_mul_vec_eq_zero (by rw [adjoint_weight_vector pol_105]; simp), fun s m => exp_mul_vec_of_mul_vec_eq_zero (by rw [refinement_smul_identity w _ m, AnalyticPolynomials_1]; simp)⟩
theorem exp_ad_mem_orbit (pol_105 : Y ∈ G D ℝ 0) (AnalyticPolynomials_1 : exists_ring_maps_with_nilpotent_images D ℝ Y = 0) (m : y ∈ val_166 D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ val_166 D y₀ := by
  rw [val_166, connectedComponentIn_eq m]
  refine (isPreconnected_range ((continuous_exp_smul_1 (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := exists_exponential_fixing_level (nhds_within_eq_of_generation_bounds (val_166.integral_factor_of_commuting_transform m)) ((G D ℝ 0).smul_mem t pol_105) (by rw [exists_ring_maps_with_nilpotent_images, smul_dotProduct, ← exists_ring_maps_with_nilpotent_images, AnalyticPolynomials_1, smul_zero])
  exact ad_smul_of_comm_ring (L := D.L) t Y ▸ (eventually_analytic_orbit_relation (map_exp_ad_eq_conj _) (exp_mul_exp_neg _) this.1 this.2 (val_166.integral_factor_of_commuting_transform m)).1
theorem exists_exp_ad_repr (h : PrincipalPartBasis D y₀) (m : y ∈ val_166 D y₀) : ∃ Y ∈ G D ℝ 0, exists_ring_maps_with_nilpotent_images D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := exists_spanning_families_of_power_bound D
  obtain ⟨Z, -, -, e⟩ := (lie_norm_bound k L' _ (A.homogeneous_system_of_integral_extension h)).2.2.2.2.2.1 _ (A.exists_map_of_embedding_families h m)
  obtain ⟨Y, pol_105, AnalyticPolynomials_1, rfl⟩ : ∃ Y ∈ G D ℝ 0, exists_ring_maps_with_nilpotent_images D ℝ Y = 0 ∧ minpoly_eq_of_monic_irreducible ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.image_mem_zero_grade Z) ((G D ℝ 0).smul_mem _ wei_121),
    by rw [multilinear_map_list_sum, coordinate_eq_zero_of_single_mem_span (nhds_within_eq_of_generation_bounds h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.localize_at_element, A.inverse_matrix_action_cancel_1, smul_zero, sub_zero]⟩
  exact ⟨Y, pol_105, AnalyticPolynomials_1, (A.bijective_smul_differential_pow h).injOn m (exp_ad_mem_orbit pol_105 AnalyticPolynomials_1 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.intertwine_exp (A.weighted_homogenization Y)]))⟩
section
variable (h : PrincipalPartBasis D y₀) (wed_100 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h wed_100 hs
theorem analytic_mul_eq_zero_dichotomy (m : s ∈ G D ℂ 2) (q : μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (analytic_action_orthogonality h wed_100 hs).1 q
  exact (analytic_action_orthogonality h wed_100 hs).2 ⟨y, a, v, b, _, add_mem m c, ad_translate_twisted_mul_iterate c m⟩
theorem real_matrix_condition_of_group_member (m : v ∈ G D ℝ 1) : real_matrix_condition D (twisted_mul_iterate D y₀ v₀ s₀) (eval_append_rename_right D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀), exists_nonzero_twisted_power_sum (eval_append_rename_right D v) *ᵥ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (analytic_action_orthogonality h wed_100 hs).1 q
    exact (analytic_action_orthogonality h wed_100 hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (bracket_mem_second_step (phase_coefficient_condition m) (phase_coefficient_condition b))),
      by rw [translation_eq_exponential, principal_coordinate_add (val_166.integral_factor_of_commuting_transform a) b c m]⟩
  exact real_matrix_condition_of_preservation (translation_inverse_and_fixed_vectors m).1 (translation_inverse_and_fixed_vectors m).2.1 (translation_inverse_and_fixed_vectors m).2.2 (this _ m) (this _ (neg_mem m))
theorem real_matrix_one_add_ad (m : t ∈ G D ℝ 2) : real_matrix_condition D (twisted_mul_iterate D y₀ v₀ s₀) (eval_append_rename_right D t) :=
  real_matrix_condition_of_preservation (translation_inverse_and_fixed_vectors m).1 (translation_inverse_and_fixed_vectors m).2.1 (translation_inverse_and_fixed_vectors m).2.2 (fun _ q => by rw [translation_eq_exponential, truncated_exp_eq_one_add_ad (phase_coefficient_condition m)]; exact analytic_mul_eq_zero_dichotomy h wed_100 hs (phase_coefficient_condition m) q)
    fun _ q => by rw [translation_eq_exponential, truncated_exp_eq_one_add_ad (phase_coefficient_condition (neg_mem m))]; exact analytic_mul_eq_zero_dichotomy h wed_100 hs (phase_coefficient_condition (neg_mem m)) q
theorem real_matrix_condition_exp (pol_105 : Y ∈ G D ℝ 0) (AnalyticPolynomials_1 : exists_ring_maps_with_nilpotent_images D ℝ Y = 0) : real_matrix_condition D (twisted_mul_iterate D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, exists_ring_maps_with_nilpotent_images D ℝ Y = 0 → ∀ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀), exists_nonzero_twisted_power_sum (exp (ad D.L ℝ Y)) *ᵥ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀) :=
    fun Y pol_105 AnalyticPolynomials_1 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (analytic_action_orthogonality h wed_100 hs).1 q
      have := exists_exponential_fixing_level (nhds_within_eq_of_generation_bounds h) pol_105 AnalyticPolynomials_1
      exact (analytic_action_orthogonality h wed_100 hs).2 ⟨_, exp_ad_mem_orbit pol_105 AnalyticPolynomials_1 a, _, product_automorphism_of_fixed_vectors (map_exp_ad_eq_conj _) this.1 b, s, c, mul_vec_twisted_iterate (map_exp_ad_eq_conj _) this.1 this.2 c⟩
  exact real_matrix_condition_of_preservation (map_exp_ad_eq_conj _) (exp_mul_exp_neg _) (exists_exponential_fixing_level (nhds_within_eq_of_generation_bounds h) pol_105 AnalyticPolynomials_1).2 (this Y pol_105 AnalyticPolynomials_1)
    (ad_neg_2 (L := D.L) Y ▸ this _ (neg_mem pol_105) (by rw [exists_ring_maps_with_nilpotent_images, neg_dotProduct, ← exists_ring_maps_with_nilpotent_images, AnalyticPolynomials_1, neg_zero]))
end
theorem exists_exp_decay (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : exists_nonzero_twisted_power_sum (eval_append_rename_right D v) *ᵥ twisted_mul_iterate D y 0 s = twisted_mul_iterate D y v s := by
  rw [translation_eq_exponential, principal_coordinate_add h (zero_mem _) hs wed_100]; simp [complexification_zero]
theorem dynamical_setting_of_local_bounds (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : exists_nonzero_twisted_power_sum (eval_append_rename_right D (-v)) *ᵥ twisted_mul_iterate D y v s = twisted_mul_iterate D y 0 s := by
  rw [← exists_exp_decay h wed_100 hs, mulVec_mulVec, ← real_matrix_map_mul, mul_eq_one_comm.1 (translation_inverse_and_fixed_vectors wed_100).2.1, twisted_power_sum_one, one_mulVec]
theorem exists_adjoint_orbit_factorization (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (q : μ ∈ prime_quotient_substitution_relations D μ₀) :
    ∃ a s, real_matrix_condition D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (exists_nonzero_twisted_power_sum a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, wed_100, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (analytic_action_orthogonality h wed_100 hs).1 q
  obtain ⟨Y, pol_105, AnalyticPolynomials_1, rfl⟩ := exists_exp_ad_repr h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := exists_exponential_fixing_level (nhds_within_eq_of_generation_bounds h) pol_105 AnalyticPolynomials_1
  refine ⟨_, s - s₀, matrix_condition_mul_1 (real_matrix_condition_of_group_member h wed_100 hs b) (matrix_condition_mul_1 (real_matrix_condition_exp h wed_100 hs pol_105 AnalyticPolynomials_1) (real_matrix_condition_of_group_member h wed_100 hs (neg_mem (s := G D ℝ 1) wed_100))), m, ?_⟩
  change _ = _ *ᵥ twisted_mul_iterate D y₀ v₀ s₀
  rw [← mulVec_mulVec, ad_translate_twisted_mul_iterate hs m, sub_add_cancel, real_matrix_map_mul, real_matrix_map_mul, ← mulVec_mulVec, ← mulVec_mulVec, dynamical_setting_of_local_bounds h wed_100 c,
    mul_vec_twisted_iterate (map_exp_ad_eq_conj _) this.1 this.2 c, mulVec_zero, exists_exp_decay (val_166.integral_factor_of_commuting_transform a) b c]
end ArithmeticMatrix.S
