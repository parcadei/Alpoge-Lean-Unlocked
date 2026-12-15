import P.AdjoinGeneratorComparison_M84995
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : finite_index_span_condition U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → rational_box_approximation_of_definable_1 ℚ B ∈ U → Ψ (rational_box_approximation_of_definable_1 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem abs_mul_entry_le_2 [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := abs_dot_product_le_1 (h i) fun l => h' l j
theorem abs_trace_transpose_mul_le [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  tensor_coordinate_dot_product A B ▸ abs_dot_product_le_1 (fun _ => h _ _) fun _ => h' _ _
theorem abs_matrix_mul_le_card_mul [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def rational_matrix_to_real : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem rational_matrix_map_eq (x : Matrix m n ℚ) : exists_positive_trace_ratio x = rational_matrix_to_real x := rfl
theorem real_matrix_map_smul (c : ℚ) (x : Matrix m n ℚ) : rational_matrix_to_real (c • x) = (c : ℝ) • rational_matrix_to_real x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem real_matrix_mem_base_change {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : exists_positive_trace_ratio x ∈ extend_matrix_subspace ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem extend_subspace_map_eq_span {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ extend_matrix_subspace K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem real_part_smul_mem_extended_subspace {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ extend_matrix_subspace ℂ U) (c : ℂ) : (c • Y).map re ∈ extend_matrix_subspace ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [exists_positive_trace_ratio]) ((extend_matrix_subspace ℝ U).smul_mem c.re (real_matrix_mem_base_change hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (extend_matrix_subspace ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((extend_matrix_subspace ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem entry_le_of_scaled_matrix {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : int_matrix_cast ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |exists_positive_trace_ratio A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem abs_symplectic_entry_le_one_1 (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem map_symplectic_matrix_2 (K : Type) [CommRing K] : rational_box_approximation_of_definable_1 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem map_bilinear_operation {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : is_projective_tensor_power g r K) :
    (bilinear_operation_bound x y).map f = bilinear_operation_bound (x.map f) (y.map f) := by
  have blo_104 : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [bilinear_operation_bound, Matrix.map_sub _ (map_sub f), Matrix.map_mul, blo_104, transpose_map]
theorem bilinear_operation_map (x y : is_projective_tensor_power g r ℚ) : rational_matrix_to_real (bilinear_operation_bound x y) = bilinear_operation_bound (rational_matrix_to_real x) (rational_matrix_to_real y) := map_bilinear_operation (Rat.castHom ℝ) x y
theorem bilinear_operation_mem_real_extension {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, bilinear_operation_bound v v' ∈ L) :
    ∀ x ∈ extend_matrix_subspace ℝ B, ∀ y ∈ extend_matrix_subspace ℝ B, bilinear_operation_bound x y ∈ extend_matrix_subspace ℝ L := fun x hx => extend_subspace_map_eq_span _ (tensor_power_pairing ℝ x) fun y hy =>
  extend_subspace_map_eq_span _ ((tensor_power_pairing ℝ).flip (exists_positive_trace_ratio y)) (fun z hz => Set.mem_of_eq_of_mem (bilinear_operation_map z y).symm (real_matrix_mem_base_change (h z hz y hy))) x hx

theorem commuting_nilpotent_derivation_reduction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (analytic_compatibility : analytic_continuation_condition_5)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : GermExpressionBound g) b s N, s.IsSymm →
      RationalAndLocalMatrixData (rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b s) 𝔨 𝔪 → finite_index_span_condition 𝔪.toSubmodule N → lie_subspace_compatible 𝔨 T → Med_100 c (local_component_lifting T) → quotient_curve_label g r ∈ 𝔨.normalizer →
      finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨).toSubmodule (f N) ∧ finite_index_span_condition (analytic_composition_bound 𝔨) (f N) ∧ finite_index_span_condition (ana_101 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := determinant_product_equations_of_pos g c hc
  obtain ⟨c2, nor_101, h1⟩ := s1 (power_series_order_ideal g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨tendsto_inv_pow_at_top_zero, exi_148, hr0⟩ := dist_le_of_rare_residue_error s1 mul_vec_eq_zero_of_det_ne_zero det_102 (power_series_order_ideal g) (power_series_order_ideal g) hc3
  obtain ⟨r1, block_projection_1, hr1⟩ := dist_le_of_rare_residue_error s1 mul_vec_eq_zero_of_det_ne_zero det_102 (power_series_order_ideal g) (Fin r) hc3
  obtain ⟨pair_eq_code_of_equality, small_conjugates_bound, eq_zero_of_rat_mul_integral⟩ := exists_polynomial_index_bound (block_submodule (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, coordinate_field_of_hypersurface_1, hf1⟩ := exists_polynomial_index_bound (block_submodule (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := exists_polynomial_index_bound (block_submodule (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have com_109 := small_conjugates_bound.comp (local_estimate_polynomial (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))
  have shifted_commutator_sandwich_eq_zero := coordinate_field_of_hypersurface_1.comp (local_estimate_polynomial (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))
  have n0 := Poly.const (Fintype.card (power_series_order_ideal g))
  refine ⟨_, ((exi_148.comp ((Poly.const (Fintype.card (power_series_order_ideal g × power_series_order_ideal g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul com_109)).mul (.const 1))).mul com_109))).add
    (block_projection_1.comp ((Poly.const (Fintype.card (power_series_order_ideal g × Fin r))).mul ((n0.mul ((Poly.const 1).mul shifted_commutator_sandwich_eq_zero)).mul shifted_commutator_sandwich_eq_zero)))).add
    (pf2.comp (local_estimate_polynomial (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))), fun 𝔨 𝔪 T γ b s N hs exists_alg_equiv_of_fixed_values hm hN hr hw => ?_⟩
  have hγ := ((exists_square_decomposition_of_quartic g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := analytic_compatibility g r T hN.1
  obtain ⟨t1, -, -, integral_base_of_positive_level⟩ := a3 𝔨 hp hw
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := (a2 _ _ _ t1).2.1 (integral_base_of_positive_level hN).1
  have wei_121 := (h4 _ hr).1
  have tez_100 := (mul_vec_eq_zero_of_det_ne_zero _ Unit c1 _ _ hc1 wei_121).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have twm_100 := (mul_vec_eq_zero_of_det_ne_zero _ Unit c2 _ _ nor_101 (h1 _ _ wei_121).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have analytic_tensor_entry := (mul_vec_eq_zero_of_det_ne_zero (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := block_normal_form_of_finite_span hm
  have ist_101 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have derivation_coordinate_eq_sum := SymplecticGroup.mem_iff'.1 γ.2
  have deriv_eq_sub_base_value := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : rational_box_approximation_of_definable_1 ℚ γ⁻¹.1 = (exists_derivation_over_algebraic_extension γ.1)⁻¹ := (inverse_matrix_mul_self γ).symm
  refine ⟨finite_index_span_condition_mono (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | rational_box_approximation_of_definable_1 ℚ z ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ pair_eq_code_of_equality (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) N)} _
      tez_100 twm_100 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    finite_index_span_condition_mono (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | rational_box_approximation_of_definable_1 ℚ z ∈ analytic_composition_bound 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) N)} _
      tez_100 analytic_tensor_entry (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), finite_index_span_condition_mono (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((lie_membership_iff m1 hp).1 hx)
    rw [common_denominator_conjugate dot_product_singleton_words hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (eq_zero_of_rat_mul_integral _ _ e) (mulRightLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∘ₗ relation_witness_weight ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_witness_weight ℚ _ * exists_derivation_over_algebraic_extension γ.1
      rw [witness_weight_eq, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v', S', evr_100, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
      have e2 : rational_box_approximation_of_definable_1 ℚ (γ⁻¹.1 * relation_witness_weight ℤ B * γ.1) = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_witness_weight ℚ (rational_box_approximation_of_definable_1 ℚ B) * exists_derivation_over_algebraic_extension γ.1 := by
        rw [matrix_extension_mul, matrix_extension_mul, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, witness_weight_eq]
        exact (lie_membership_iff m1 hp).2 (eventually_filtration_succ_eq m1 hp hw evr_100).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, ist_101, Matrix.mul_one, ← Matrix.mul_assoc, ist_101, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) derivation_coordinate_eq_sum deriv_eq_sub_base_value]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact abs_trace_transpose_mul_le (abs_mul_entry_le_2 (abs_mul_entry_le_2 abs_symplectic_entry_le_one_1 hx.2) abs_symplectic_entry_le_one_1) hy.2
  · refine ⟨_, (count_le_succ_height_mul_pi g _ _ n1).1 _ (real_matrix_mem_base_change hx), ?_⟩
    have e1 : (finite_type_of_open_fiber_point (local_component_lifting T))⁻¹ = -(complex_of_rooted_direction_system (local_component_lifting T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [finite_type_of_open_fiber_point, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (complex_of_rooted_direction_system _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, finite_type_of_open_fiber_point, map_symplectic_matrix_2]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((mem_coordinate_subspace_iff m1).1 hx)
    rw [affine_matrix_action_formula dot_product_singleton_words hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∘ₗ relation_term_family ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, lie_block_vector_projection, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v', S', evr_100, -, blm_100⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
      have e2 : rational_box_approximation_of_definable_1 ℚ (γ⁻¹.1 * relation_term_family ℤ B) = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_term_family ℚ (rational_box_approximation_of_definable_1 ℚ B) := by rw [matrix_extension_mul, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, lie_block_vector_projection, ← (blm_100 rfl rfl).1]
        exact (eventually_filtration_succ_eq m1 hp hw evr_100).2.1
      · rw [← Matrix.mul_assoc, ist_101, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, derivation_coordinate_eq_sum]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact abs_trace_transpose_mul_le (abs_mul_entry_le_2 abs_symplectic_entry_le_one_1 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (power_growth_estimate_of_le_pow x hx).1, ?_⟩
    rw [finite_type_of_open_fiber_point, map_symplectic_matrix_2, rational_box_approximation_of_definable_1, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((mem_iff_zero_block_mem m1).1 hx)
    rw [affine_matrix_action_formula dot_product_singleton_words hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, pairing_eq_zero_of_orthogonal, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (lie_block_lower_projection 0 0 0 x).symm (push (hf2 _ _ e) (lower_block_projection_1 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
    obtain ⟨v', S', evr_100, -, blm_100⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
    refine ⟨?_, lower_block_projection_1 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, lie_block_lower_projection, ← (blm_100 rfl rfl).2 rfl]
    exact (eventually_filtration_succ_eq m1 hp hw evr_100).2.2

end is_admissible_matrix.period_coordinate_list
