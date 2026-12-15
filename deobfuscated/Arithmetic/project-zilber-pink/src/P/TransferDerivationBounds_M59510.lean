import P.EvalAppendRenameRight_M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix Complex finite_scale_index finite_scale_index.L Set
open is_admissible_matrix (exists_nonzero_twisted_power_sum)
variable {n : ℕ} {D : ApproximateRootTranslations n} {y v : complex_coordinate_condition n ℝ} {s μ μ₀ : complex_coordinate_condition n ℂ} {a c c' : transform_compatible n ℝ} {ι : Type} (ρ : ι → complex_coordinate_condition n ℂ) {χ : complex_coordinate_condition n ℚ}

def Int_100 : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem mem_of_abs_le {f g : ι → ℝ} (h : g ∈ Int_100 ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ Int_100 ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem constant_mem_realization (x : ℝ) : (fun _ => x) ∈ Int_100 ρ := (Int_100 ρ).algebraMap_mem x
theorem sum_mem_integral_lie_realization {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ Int_100 ρ) : (fun t => ∑ k, f k t) ∈ Int_100 ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def theta_conjugation_relation : Subalgebra ℝ (ι → transform_compatible n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ Int_100 ρ}
  mul_mem' h h' i j := sum_mem_integral_lie_realization ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := constant_mem_realization ρ _
theorem constant_matrix_mem (A : transform_compatible n ℝ) : (fun _ => A) ∈ theta_conjugation_relation ρ := fun _ _ => constant_mem_realization ρ _
theorem matrix_coefficient_mem_realization {F : ι → transform_compatible n ℝ} (h : F ∈ theta_conjugation_relation ρ) (u v : complex_coordinate_condition n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ Int_100 ρ :=
  sum_mem_integral_lie_realization ρ fun i => mul_mem (constant_mem_realization ρ _) (sum_mem_integral_lie_realization ρ fun j => mul_mem (h i j) (constant_mem_realization ρ _))
theorem ad_comp_mem_theta_relation (f : ℂ →ₗ[ℝ] ℝ) (P : transform_compatible n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ theta_conjugation_relation ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ matrix_to_derivation_polynomial D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem negated_coordinates_theta_relation {x : ι → complex_coordinate_condition n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ theta_conjugation_relation ρ) : (fun t => eval_append_rename_right D (x t)) ∈ theta_conjugation_relation ρ ∧ (fun t => eval_append_rename_right D (-x t)) ∈ theta_conjugation_relation ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((theta_conjugation_relation ρ).smul_mem (pow_mem h 2) _), by
    simp only [eval_append_rename_right, ad_neg_2]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((theta_conjugation_relation ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def transfer_derivation_bounds (D : ApproximateRootTranslations n) (x : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℝ := local_matrix_subgroup D ℝ *ᵥ x - exists_ring_maps_with_nilpotent_images D ℝ x • derivation_valuation_bound_mono ℝ D.w
def eventually_bounded_family_relation_of_mem_adjoin (D : ApproximateRootTranslations n) (χ : complex_coordinate_condition n ℚ) (y x : complex_coordinate_condition n ℝ) : ℝ := -(transfer_derivation_bounds D x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) *ᵥ transfer_derivation_bounds D x) + exists_ring_maps_with_nilpotent_images D ℝ x ^ 2 +
  derivation_valuation_bound_mono ℝ χ ⬝ᵥ (ad D.L ℝ (scaled_corrections_mem_valuation_subring D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ scaled_corrections_mem_valuation_subring D ℝ *ᵥ x + (BinaryPolynomial_1 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial_1 D ℝ *ᵥ x
def coordinate_expansion_condition (D : ApproximateRootTranslations n) (χ : complex_coordinate_condition n ℚ) : transform_compatible n ℝ := scaled_mul_mem_filtration D.L ℝ + ZeroFreePolydisc D ℝ χ + (BinaryPolynomial_1 D ℝ)ᵀ * BinaryPolynomial_1 D ℝ
theorem pairing_eq_sum_of_dot_products (u z : complex_coordinate_condition n ℝ) : u ⬝ᵥ coordinate_expansion_condition D χ *ᵥ z = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z - derivation_valuation_bound_mono ℝ χ ⬝ᵥ ad D.L ℝ (scaled_corrections_mem_valuation_subring D ℝ *ᵥ u) *ᵥ scaled_corrections_mem_valuation_subring D ℝ *ᵥ z +
    (BinaryPolynomial_1 D ℝ *ᵥ u) ⬝ᵥ BinaryPolynomial_1 D ℝ *ᵥ z := by
  rw [coordinate_expansion_condition, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, dot_matrix_eq_neg_adjoint_pairing, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : PrincipalPartBasis D y) (p : GeneratedDegreeBound D y (derivation_valuation_bound_mono ℝ χ))
include h p
theorem quadratic_form_pos_of_ne_zero {x : complex_coordinate_condition n ℝ} (z : x ≠ 0) : 0 < eventually_bounded_family_relation_of_mem_adjoin D χ y x := by
  have a : transfer_derivation_bounds D x ≠ 0 → transfer_derivation_bounds D x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) *ᵥ transfer_derivation_bounds D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (local_matrix_mul_vec_mem x) ((G D ℝ 0).smul_mem _ wei_121))).2 c (by rw [← exists_primitive_root_decomposition]; exact coordinate_eq_zero_of_single_mem_span (nhds_within_eq_of_generation_bounds h) _)
  have b := p _ (supported_monomial_degree_bound x)
  rw [mulVec_mulVec] at b
  have a' : transfer_derivation_bounds D x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) *ᵥ transfer_derivation_bounds D x ≤ 0 := (eq_or_ne (transfer_derivation_bounds D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ derivation_valuation_bound_mono ℝ χ ⬝ᵥ (ad D.L ℝ (scaled_corrections_mem_valuation_subring D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ scaled_corrections_mem_valuation_subring D ℝ *ᵥ x :=
    (eq_or_ne (scaled_corrections_mem_valuation_subring D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (BinaryPolynomial_1 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial_1 D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (exists_ring_maps_with_nilpotent_images D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [eventually_bounded_family_relation_of_mem_adjoin] at q
  have e0 : transfer_derivation_bounds D x = 0 := by_contra fun e => by linarith [a e]
  rw [transfer_derivation_bounds, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show exists_ring_maps_with_nilpotent_images D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← exists_approx_of_decomposition_invariant (D := D) x, e0, show scaled_corrections_mem_valuation_subring D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (BinaryPolynomial_1 D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial_1 D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem exists_pos_coordinate_bound : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * eventually_bounded_family_relation_of_mem_adjoin D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).exists_forall_le' (f := eventually_bounded_family_relation_of_mem_adjoin D χ y) (a := 0)
    (Continuous.continuousOn (by unfold eventually_bounded_family_relation_of_mem_adjoin transfer_derivation_bounds exists_ring_maps_with_nilpotent_images; fun_prop)) fun x m => quadratic_form_pos_of_ne_zero h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [eventually_bounded_family_relation_of_mem_adjoin, transfer_derivation_bounds, exists_ring_maps_with_nilpotent_images]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : complex_coordinate_condition n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : transfer_derivation_bounds D (t • u) = t • transfer_derivation_bounds D u := by simp only [transfer_derivation_bounds, exists_ring_maps_with_nilpotent_images, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : eventually_bounded_family_relation_of_mem_adjoin D χ y (t • u) = t ^ 2 * eventually_bounded_family_relation_of_mem_adjoin D χ y u := by
    simp only [eventually_bounded_family_relation_of_mem_adjoin, e1, exists_ring_maps_with_nilpotent_images, mulVec_smul, smul_dotProduct, dotProduct_smul, ad_smul_of_comm_ring, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem is_unit_det_coordinate_expansion : IsUnit (coordinate_expansion_condition D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (coordinate_expansion_condition D χ).mulVecLin).2 fun z e => by_contra fun c => (quadratic_form_pos_of_ne_zero h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (pairing_eq_sum_of_dot_products u z).symm.trans (by rw [show coordinate_expansion_condition D χ *ᵥ z = 0 from e, dotProduct_zero])
  have com_109 : ∀ u, scaled_mul_mem_filtration D.L ℝ *ᵥ local_matrix_subgroup D ℝ *ᵥ u = scaled_mul_mem_filtration D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) u, mulVec_add, mulVec_add, form_mul_vec_eq_zero (supported_monomial_degree_bound u), form_mul_vec_eq_zero (dot_product_singleton_words u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = 0 := fun u => by
    rw [scaled_pairing_comm, ← com_109, scaled_pairing_comm]; simpa [zero_grade_matrix_actions (local_matrix_mul_vec_mem u), ad_zero_2, -mulVec_mulVec] using f (local_matrix_subgroup D ℝ *ᵥ u)
  have t : exists_ring_maps_with_nilpotent_images D ℝ z = 0 := by rw [multilinear_map_list_sum, scaled_pairing_comm z, k, mul_zero]
  have m := ad_mul_vec_mem h.1 (supported_monomial_degree_bound z)
  have f1 := f (ad D.L ℝ y *ᵥ scaled_corrections_mem_valuation_subring D ℝ *ᵥ z)
  have f2 := f (BinaryPolynomial_1 D ℝ *ᵥ z)
  rw [k, (matrix_actions_of_mem_middle m).2.1, (matrix_actions_of_mem_middle m).2.2, ad_mul_vec_eq_neg_swap] at f1
  rw [k, (exists_evaluation_multiplier (dot_product_singleton_words z)).2.1, (exists_evaluation_multiplier (dot_product_singleton_words z)).2.2, ad_zero_2] at f2
  rw [eventually_bounded_family_relation_of_mem_adjoin, transfer_derivation_bounds, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, scaled_pairing_comm, com_109, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem exists_form_preserving_matrix (h : PrincipalPartBasis D y) (hc : SurjectiveParabolicLieEndomorphism D.L c) (e : c * c' = 1) (w : c *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, eventually_bounded_family_relation_of_mem_adjoin D χ (c *ᵥ y) (c *ᵥ x) = eventually_bounded_family_relation_of_mem_adjoin D χ y x) ∧ cᵀ * coordinate_expansion_condition D χ * c = coordinate_expansion_condition D χ := by
  have p : ∀ x, local_matrix_subgroup D ℝ *ᵥ c *ᵥ x = c *ᵥ local_matrix_subgroup D ℝ *ᵥ x ∧ scaled_corrections_mem_valuation_subring D ℝ *ᵥ c *ᵥ x = c *ᵥ scaled_corrections_mem_valuation_subring D ℝ *ᵥ x ∧ BinaryPolynomial_1 D ℝ *ᵥ c *ᵥ x = BinaryPolynomial_1 D ℝ *ᵥ x := fun x => by
    have := lift_unique_of_jacobian (product_automorphism_of_fixed_vectors hc w (local_matrix_mul_vec_mem x)) (product_automorphism_of_fixed_vectors hc w (supported_monomial_degree_bound x)) (product_automorphism_of_fixed_vectors hc w (dot_product_singleton_words x))
    rwa [← mulVec_add, ← mulVec_add, exists_approx_of_decomposition_invariant, f _ (dot_product_singleton_words x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.scaled_mul_mem_filtration e]
  refine ⟨fun x => ?_, exists_endomorphism_of_transcendence_basis fun u z => ?_⟩
  · have t : exists_ring_maps_with_nilpotent_images D ℝ (c *ᵥ x) = exists_ring_maps_with_nilpotent_images D ℝ x := by rw [multilinear_map_list_sum, multilinear_map_list_sum, ← k x, w]
    have g : transfer_derivation_bounds D (c *ᵥ x) = c *ᵥ transfer_derivation_bounds D x := by rw [transfer_derivation_bounds, transfer_derivation_bounds, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [eventually_bounded_family_relation_of_mem_adjoin, t, g, p, hc.affine_map_intertwines e, ← mulVec_mulVec, ← hc.exists_integral_commutator_expansion, k, f _ (bracket_mem_second_step (supported_monomial_degree_bound x) (ad_mul_vec_mem h.1 (supported_monomial_degree_bound x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [pairing_eq_sum_of_dot_products, p, k, ← hc.exists_integral_commutator_expansion, f _ (bracket_mem_second_step (supported_monomial_degree_bound u) (supported_monomial_degree_bound z))]
theorem exists_embedding_tensor_retraction (h : PrincipalPartBasis D y) (wed_100 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (local_matrix_subgroup D ℂ *ᵥ twisted_mul_iterate D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ twisted_mul_iterate D y v s) = v ∧ reLm ∘ (BinaryPolynomial_1 D ℂ *ᵥ twisted_mul_iterate D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := iterate_mul_ad_formula h wed_100 hs
  rw [a, b, c, adjoint_block_action, adjoint_block_action]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [block_mem_lie_algebra_iff, derivation_valuation_bound_mono]
theorem trace_span_of_paired_scalars {y' : complex_coordinate_condition n ℝ} {s' : complex_coordinate_condition n ℂ} (h : PrincipalPartBasis D y) (h' : PrincipalPartBasis D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : real_matrix_condition D μ₀ a)
    (e : exists_nonzero_twisted_power_sum a *ᵥ twisted_mul_iterate D y 0 s = twisted_mul_iterate D y' 0 s') : (eval_append_rename_right D (reLm ∘ s - reLm ∘ s') * a) *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w ∧
      (eval_append_rename_right D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [twisted_mul_iterate_zero h hs, twisted_mul_iterate_zero h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← complexify_weight_vector, block_mul_vec, block_mul_vec, exists_cartan_fixed_pointwise b.2.2.1 hs] at e
  have m := sub_mem (comp_real_linear_mem reLm hs) (comp_real_linear_mem reLm hs')
  have m' := sub_mem (comp_real_linear_mem imLm hs) (comp_real_linear_mem imLm hs')
  have e1 : a *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [block_mem_lie_algebra_iff] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [block_mem_lie_algebra_iff] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have spe_100 := SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion b.2.1 y (derivation_valuation_bound_mono ℝ D.w)
  rw [e1, e2] at spe_100
  simp only [adjoint_weight_vector (k := 0) h.1, adjoint_weight_vector (k := 0) h'.1, adjoint_weight_vector m', ad_add_3, add_mulVec, mulVec_add, mulVec_smul, ad_mul_vec_eq_zero_of_grade_two m' m, h'.2.2.2 t m] at spe_100
  have finite_prime_condition_of_max_valuation_diff : u = 0 := by simpa using spe_100
  simp only [← mulVec_mulVec, e1, e2, finite_prime_condition_of_max_valuation_diff, eval_append_rename_right, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, adjoint_weight_vector m,
    ad_mul_vec_eq_zero_of_grade_two m m, ad_mul_vec_eq_neg_swap t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (q : μ ∈ prime_quotient_substitution_relations D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖exists_nonzero_twisted_power_sum a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, wed_100, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (analytic_action_orthogonality h wed_100 hs).1 q
  have hy := val_166.integral_factor_of_commuting_transform m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_generated_degree_bound_1 (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := exists_pos_coordinate_bound (χ := χ) hy p
  have u := is_unit_det_coordinate_expansion (χ := χ) hy p
  let ρ := fun a : {a // real_matrix_condition D (twisted_mul_iterate D y₀ v₀ s₀) a} => exists_nonzero_twisted_power_sum a.1 *ᵥ twisted_mul_iterate D y v s
  have k : ∀ a, ∃ c c' : transform_compatible n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * eventually_bounded_family_relation_of_mem_adjoin D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (local_matrix_subgroup D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (coordinate_expansion_condition D χ)⁻¹ * (c'ᵀ * coordinate_expansion_condition D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (BinaryPolynomial_1 D ℂ *ᵥ ρ a) → a.1 = eval_append_rename_right D v' * eval_append_rename_right D (-t) * c * eval_append_rename_right D (-v) ∧
          a.1⁻¹ = eval_append_rename_right D v * c' * eval_append_rename_right D t * eval_append_rename_right D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (analytic_action_orthogonality h wed_100 hs).1 (transform_mem_substitution_relations a.2 q)
    obtain ⟨c0, c1, c2⟩ := exists_embedding_tensor_retraction (val_166.integral_factor_of_commuting_transform m') b' d'
    have A := matrix_condition_mul_1 (real_matrix_condition_of_group_member h wed_100 hs (neg_mem b')) (matrix_condition_mul_1 a.2 (real_matrix_condition_of_group_member h wed_100 hs b))
    have T := sub_mem (comp_real_linear_mem reLm d) (comp_real_linear_mem reLm d')
    have C := matrix_condition_mul_1 (real_matrix_one_add_ad h wed_100 hs T) A
    obtain ⟨w, z⟩ := trace_span_of_paired_scalars hy (val_166.integral_factor_of_commuting_transform m') d d' A (by
      rw [real_matrix_map_mul, real_matrix_map_mul, ← mulVec_mulVec, ← mulVec_mulVec, exists_exp_decay hy b d, e, dynamical_setting_of_local_bounds (val_166.integral_factor_of_commuting_transform m') b' d'])
    generalize hc : eval_append_rename_right D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', ist_101⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := exists_form_preserving_matrix (χ := χ) hy C.2.1 ist_101 w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, ist_101, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * coordinate_expansion_condition D χ = coordinate_expansion_condition D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, ist_101, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have ite_101 := mul_eq_one_comm.1 ist_101
    have derivation_coordinate_eq_sum := (translation_inverse_and_fixed_vectors b).2.1
    have deriv_eq_sub_base_value := (translation_inverse_and_fixed_vectors b').2.1
    have tensor_valuation_bound := mul_eq_one_comm.1 (translation_inverse_and_fixed_vectors T).2.1
    subst hc
    generalize eval_append_rename_right D v = X, eval_append_rename_right D (-v) = X', eval_append_rename_right D v' = Y, eval_append_rename_right D (-v') = Y', eval_append_rename_right D (-(_ - _)) = Z', eval_append_rename_right D (_ - _) = Z at ite_101 derivation_coordinate_eq_sum deriv_eq_sub_base_value tensor_valuation_bound ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * derivation_coordinate_eq_sum) - deriv_eq_sub_base_value * a.1 * X * X' - Y * tensor_valuation_bound * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * ite_101 * X' + derivation_coordinate_eq_sum - X * c' * Z * Y' * a.1 * derivation_coordinate_eq_sum)⟩
  choose c c' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using k
  have Y := ad_comp_mem_theta_relation (D := D) ρ (-imLm) (local_matrix_subgroup D ℂ)
  have V := negated_coordinates_theta_relation ρ (ad_comp_mem_theta_relation (D := D) ρ ((2 : ℝ) • reLm) (scaled_corrections_mem_valuation_subring D ℂ))
  have T := negated_coordinates_theta_relation (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (BinaryPolynomial_1 D ℂ *ᵥ ρ a)) (by
    simp only [ad_sub_1]; exact sub_mem (constant_matrix_mem ρ _) (ad_comp_mem_theta_relation ρ _ _))
  have n1 : c' ∈ theta_conjugation_relation ρ := fun i j => mem_of_abs_le ρ (add_mem (one_mem _) (mul_mem (constant_mem_realization ρ ε) (add_mem (add_mem (add_mem (neg_mem (matrix_coefficient_mem_realization ρ
    (mul_mem (constant_matrix_mem ρ _) (add_mem (one_mem _) ((theta_conjugation_relation ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (constant_mem_realization ρ _))
      (matrix_coefficient_mem_realization ρ (mul_mem (constant_matrix_mem ρ _) Y) _ _)) (constant_mem_realization ρ _)))) fun a => shifted_commutator_sandwich_eq_zero a i j
  have power_growth_estimate_of_le_pow : c ∈ theta_conjugation_relation ρ := (congrArg (· ∈ theta_conjugation_relation ρ) (funext mul_106)).mpr
    (mul_mem (constant_matrix_mem ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ theta_conjugation_relation ρ from fun i j => n1 j i) (constant_matrix_mem ρ _)))
  have polynomial_bound_by_sixth_power := (congrArg (· ∈ theta_conjugation_relation ρ) (funext fun a => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) power_growth_estimate_of_le_pow) (constant_matrix_mem ρ _))
  have eight_mul_sq_le_add_three_cube := (congrArg (· ∈ theta_conjugation_relation ρ) (funext fun a => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (constant_matrix_mem ρ _) n1) T.1) V.2)
  have norm_bound_operator_action : ∀ f ∈ Int_100 ρ, (fun a => |f a|) ∈ Int_100 ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := sum_mem_integral_lie_realization ρ fun p : Fin n × Fin n => add_mem (norm_bound_operator_action _ (polynomial_bound_by_sixth_power p.1 p.2)) (norm_bound_operator_action _ (eight_mul_sq_le_add_three_cube p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def mem_valuation_subring_of_over (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) : Subgroup (matrix_transformation_group n) where
  carrier := {γ | real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ γ)}
  mul_mem' a b := (congrArg (real_matrix_condition D μ₀) (lift_mul_eq_lift_add _ _)).mpr (matrix_condition_mul_1 a b)
  one_mem' := (congrArg (real_matrix_condition D μ₀) matrix_lift_one).mpr identity_product_field_automorphism
  inv_mem' a := (congrArg (real_matrix_condition D μ₀) (inv_eq_right_inv (lift_mul_inv_and_inv_mul _).1)).mp (product_automorphism_inv a)
theorem exists_finite_index_valuation_subgroup {Γ : Subgroup (matrix_transformation_group n)} : is_arithmetic_subgroup D μ₀ Γ ↔ Γ ≤ mem_valuation_subring_of_over D μ₀ ∧ (Γ.subgroupOf (mem_valuation_subring_of_over D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (mem_valuation_subring_of_over D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (mem_valuation_subring_of_over D μ₀ ⧸ Γ.subgroupOf (mem_valuation_subring_of_over D μ₀)) := .of_surjective
      (fun t : (mem_valuation_subring_of_over D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (mem_valuation_subring_of_over D μ₀).mul_mem γ.2 ((mem_valuation_subring_of_over D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : mem_valuation_subring_of_over D μ₀ ⧸ Γ.subgroupOf (mem_valuation_subring_of_over D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (mem_valuation_subring_of_over D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem algebraic_adjoin_of_dimension_gap : zilber_pink_height_bound_13 := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨matrix_condition_mul_1 a b, product_automorphism_inv a⟩, fun μ q => ⟨fun s m => ?_, exists_adjoint_orbit_factorization h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, wed_100, hs, rfl⟩ := h₀
    exact analytic_mul_eq_zero_dichotomy h wed_100 hs m q
  obtain ⟨-, a⟩ := exists_finite_index_valuation_subgroup.1 a
  obtain ⟨-, b⟩ := exists_finite_index_valuation_subgroup.1 b
  refine ⟨(Γ.subgroupOf (mem_valuation_subring_of_over D μ₀) ⊓ Γ'.subgroupOf (mem_valuation_subring_of_over D μ₀)).normalCore.map (mem_valuation_subring_of_over D μ₀).subtype, ?_,
    exists_finite_index_valuation_subgroup.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (mem_valuation_subring_of_over D μ₀) ⊓ Γ'.subgroupOf (mem_valuation_subring_of_over D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (mem_valuation_subring_of_over D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end ArithmeticMatrix.S
