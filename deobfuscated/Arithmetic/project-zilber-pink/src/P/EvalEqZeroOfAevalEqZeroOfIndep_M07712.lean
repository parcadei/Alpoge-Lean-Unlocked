import P.ExistsIntegralAdjointSeparator_M58252
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem rational_linear_map_mul (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem eval_eq_zero_of_aeval_eq_zero_of_indep [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ extend_matrix_subspace K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((rational_linear_map_mul l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((extend_matrix_subspace K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem map_rat_transpose_mul [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, rational_linear_map_mul]
theorem map_mul_rat_cast [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), rational_linear_map_mul, mul_comm (l _)]
theorem complexify_rational_matrix (D : Matrix m n ℚ) : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem real_matrix_map_mul [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_transform_mul_1 [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : exists_positive_trace_ratio (A * B) = exists_positive_trace_ratio A * exists_positive_trace_ratio B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem map_block_construction_1 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ) :
    (bounded_aeval_of_common_denominator c a v S).map l = bounded_aeval_of_common_denominator (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← map_symplectic_matrix_2 ℂ, ← map_rational_box, map_mul_rat_cast, map_symplectic_matrix_2]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  rw [map_apply, bounded_aeval_of_common_denominator, bounded_aeval_of_common_denominator, specialize_block_matrix, specialize_block_matrix, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def symplectic_similitude_restriction : IteratedIdealBounds r R →ₗ[R] IteratedIdealBounds r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem is_symm_congr {S : IteratedIdealBounds r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem bilinear_operation_mul_right (x y : is_projective_tensor_power g r R) : bilinear_operation_bound (x * D) (y * D) = Dᵀ * bilinear_operation_bound x y * D := by
  simp only [bilinear_operation_bound, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def exists_scaled_comparison_maps (m1 : block_coordinate_linearity_and_recovery) : (R × upper_half_plane_relation g R × is_projective_tensor_power g r R × IteratedIdealBounds r R) →ₗ[R] upper_half_plane_relation (g + r') R :=
  assemble_block_linear_map R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (symplectic_similitude_restriction D)))
theorem comparison_map_lie (m1 : block_coordinate_linearity_and_recovery) (x y : R × upper_half_plane_relation g R × is_projective_tensor_power g r R × IteratedIdealBounds r R) (h : PlaceSpecialization x.2.1) (h' : PlaceSpecialization y.2.1) :
    ∃ z, assemble_block_linear_map R m1 z = ⁅assemble_block_linear_map R m1 x, assemble_block_linear_map R m1 y⁆ ∧ exists_scaled_comparison_maps D m1 z = ⁅exists_scaled_comparison_maps D m1 x, exists_scaled_comparison_maps D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : upper_half_plane_relation g R) v S, exists_scaled_comparison_maps D m1 (c, a, v, S) = bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (block_matrix_commutator c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, block_matrix_commutator _ _ _ _ _ _ m1 h h']
  simp only [bilinear_operation_mul_right, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem phase_coordinates_eq (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate τ v s) = derivation_to_triples τ * exists_nonzero_twisted_power_sum v := by
  ext i j
  simp only [adjoint_conjugate_bracket_coordinates, field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem lower_right_block (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : (field_range_le_of_ratios_generate τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((exists_nonzero_twisted_power_sum v.toRows₂)ᵀ * (derivation_to_triples τ * exists_nonzero_twisted_power_sum v) + (derivation_to_triples τ * exists_nonzero_twisted_power_sum v)ᵀ * exists_nonzero_twisted_power_sum v.toRows₂) := by
  ext i j
  simp only [field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : block_coordinate_linearity_and_recovery) {𝔩 𝔪 : Lie (g + r)} {T : WittCoordinateLift (g + r)}
theorem transformed_form_mem {c a v S} (h : bounded_aeval_of_common_denominator c a v S ∈ 𝔩) : bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D) ∈ exi_101 D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem bounded_eval_map_mul_denominator (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ) :
    (bounded_aeval_of_common_denominator c a (v * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D)) ((exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * S * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))).map l = bounded_aeval_of_common_denominator (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [map_block_construction_1, complexify_rational_matrix, map_mul_rat_cast, map_mul_rat_cast, map_rat_transpose_mul]
theorem pull_preserves_transform (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : pull D T ∈ theta_coordinate_value_pow_four_transform g r' ∧ local_component_lifting (pull D T) = local_component_lifting T ∧
    elliptic_quotient_parameter (pull D T) = elliptic_quotient_parameter T * exists_positive_trace_ratio D ∧ is_semisimple_ad_of_commuting (pull D T) = (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * is_semisimple_ad_of_commuting T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) :=
  have h := (ad_cube_apply_eq_ad_apply g r').2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T * exists_positive_trace_ratio D) _ (is_symm_congr (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D)) ((ad_cube_apply_eq_ad_apply g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem projective_matrix_relation (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ v S, transfer_invariant_valuation_predicate T = bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) v S ∧
    transfer_invariant_valuation_predicate (pull D T) = bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) (v * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D)) ((exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * S * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := pull_preserves_transform D ad_cube_apply_eq_ad_apply hT
  refine ⟨_, _, (number_field_polynomial_data_2 g r T hT).2.2.1, ?_⟩
  rw [(number_field_polynomial_data_2 g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (complex_of_rooted_direction_system _), bilinear_operation_mul_right]
  simp only [real_matrix_map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem common_denominator_congruence (hp : ∀ A ∈ 𝔩, rational_block_condition A) {A} : A ∈ exi_101 D 𝔩 ↔ ∃ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔩 ∧ A = bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔩 ∧ A = bounded_aeval_of_common_denominator c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (assemble_block_linear_map ℚ m1)).map (exists_scaled_comparison_maps D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := comparison_map_lie D m1 x y (exists_specialization_decomposition m1 (hp _ hx)).1 (exists_specialization_decomposition m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem rational_block_closure (hp : ∀ A ∈ 𝔩, rational_block_condition A) : ∀ A ∈ exi_101 D 𝔩, rational_block_condition A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (common_denominator_congruence D m1 hp).1 h
  (theta_elimination_iff m1).2 ⟨c, a, _, _, (exists_specialization_decomposition m1 (hp _ h)).1, is_symm_congr D (exists_specialization_decomposition m1 (hp _ h)).2, e⟩
theorem lie_subspace_compatible_lift (hp : ∀ A ∈ 𝔩, rational_block_condition A) (hp' : ∀ A ∈ 𝔪, rational_block_condition A) (h : 𝔪 ≤ 𝔩.normalizer) : exi_101 D 𝔪 ≤ (exi_101 D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (common_denominator_congruence D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (common_denominator_congruence D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := comparison_map_lie D m1 (c, a, v, S) (c', a', v', S') (exists_specialization_decomposition m1 (hp' _ h1)).1 (exists_specialization_decomposition m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (transformed_form_mem D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem subobject_pull_eq (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : subobject_of_weighted_submodule (pull D T) = exi_101 D (subobject_of_weighted_submodule T) := by
  obtain ⟨v, S, e1, e2⟩ := projective_matrix_relation D ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 hT
  obtain ⟨a1, a2, -⟩ := (core_condition_22 g r).2.2 T hT
  obtain ⟨evr_100, blm_100, -⟩ := (core_condition_22 g r').2.2 _ (pull_preserves_transform D ad_cube_apply_eq_ad_apply hT).1
  have h1 := (eval_eq_zero_of_aeval_eq_zero_of_indep (U := (subobject_of_weighted_submodule (pull D T)).toSubmodule)).1 evr_100.2.2
  simp only [e2, bounded_eval_map_mul_denominator] at h1
  refine le_antisymm (blm_100 _ ((eval_eq_zero_of_aeval_eq_zero_of_indep (U := (exi_101 D (subobject_of_weighted_submodule T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (eval_eq_zero_of_aeval_eq_zero_of_indep (U := (subobject_of_weighted_submodule T).toSubmodule)).1 a1.2.2 l
    rw [e1, map_block_construction_1] at this
    rw [e2, bounded_eval_map_mul_denominator]
    exact transformed_form_mem D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (common_denominator_congruence D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((subobject_of_weighted_submodule (pull D T)).toSubmodule.comap (exists_scaled_comparison_maps D m1)).map (assemble_block_linear_map ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := comparison_map_lie D m1 x y (exists_specialization_decomposition m1 (evr_100.2.1 _ hx)).1 (exists_specialization_decomposition m1 (evr_100.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (subobject_of_weighted_submodule (pull D T) : Set _)) h2 ((subobject_of_weighted_submodule _).lie_mem hx hy), h1⟩⟩
    ((eval_eq_zero_of_aeval_eq_zero_of_indep (U := ((subobject_of_weighted_submodule (pull D T)).toSubmodule.comap (exists_scaled_comparison_maps D m1)).map (assemble_block_linear_map ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, map_block_construction_1]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (parameters_eq_of_evaluation_eq c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (subobject_of_weighted_submodule _).add_mem h3 ((subobject_of_weighted_submodule _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [exists_nonzero_twisted_power_sum]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [symplectic_similitude_restriction, Matrix.mul_apply]
theorem lie_subspace_compatible_pull (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (h : lie_subspace_compatible 𝔩 T) : lie_subspace_compatible (exi_101 D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (core_condition_22 g r).2.2 T h.1
  rw [((core_condition_22 g r').2.2 _ (pull_preserves_transform D ad_cube_apply_eq_ad_apply h.1).1).2.2.2.1 _ (rational_block_closure D m1 h.2.1), subobject_pull_eq D m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 h.1]
  exact lie_subspace_compatible_lift D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem pullback_auxiliary_condition (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : pull D '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ analytic_sequence_of_auxiliary_hypotheses (exi_101 D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := projective_matrix_relation D ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 hT
  obtain ⟨v', S', h_loc_19995, h_loc_9570⟩ := projective_matrix_relation D ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 h.1
  refine ⟨(pull_preserves_transform D ad_cube_apply_eq_ad_apply h.1).1, (eval_eq_zero_of_aeval_eq_zero_of_indep (U := (exi_101 D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (eval_eq_zero_of_aeval_eq_zero_of_indep (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, h_loc_19995, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, map_block_construction_1] at this
  rw [e2, h_loc_9570, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, bounded_eval_map_mul_denominator]
  exact transformed_form_mem D this

theorem projective_reduction_of_period_data (l1 : coefficientNorm_1) (exi_119 : SiegelGeometry.period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (analytic_compatibility : analytic_continuation_condition_5) (h : lie_subspace_compatible 𝔩 T)
    (hw : quotient_curve_label g r ∈ subobject_of_weighted_submodule T) : analytic_sequence_of_auxiliary_hypotheses (exi_101 D 𝔩) (pull D T) ⊆ pull D '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ ∀ 𝔢 : Sub r, bounded_doubled_coordinates g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → dyadic_quadratic_valuation_bound (exi_101 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ dyadic_quadratic_valuation_bound 𝔩 T := by
  have hp := h.2.1
  have h' := lie_subspace_compatible_pull D m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 h
  obtain ⟨a1, -, -, a2, -⟩ := (core_condition_22 g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : quotient_curve_label g r' ∈ (exi_101 D 𝔩).normalizer := lie_subspace_compatible_lift D m1 hp a1.2.1 hn (by
    simpa only [quotient_curve_label, Matrix.zero_mul, Matrix.mul_zero] using transformed_form_mem D hw)
  obtain ⟨c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := pull_preserves_transform D ad_cube_apply_eq_ad_apply h.1
  obtain ⟨-, blm_100, def_100, par_102⟩ := analytic_compatibility g r T h.1
  obtain ⟨t, -, -, auxiliary_height_bound⟩ := def_100 𝔩 hp (hn hw)
  obtain ⟨n1, tez_100, d1⟩ := auxiliary_height_bound h
  obtain ⟨-, h_loc_12487, h_loc_16658, -⟩ := analytic_compatibility g r' _ c0
  obtain ⟨t', -, -, h_le_2935⟩ := h_loc_16658 _ h'.2.1 hw'
  obtain ⟨h_loc_8981, h_loc_14471, h_loc_7169⟩ := h_le_2935 h'
  have power_growth_estimate_of_le_pow := ((blm_100 _ _ _ t).2.1 n1).1
  have h_loc_19741 := ((h_loc_12487 _ _ _ t').2.1 h_loc_8981).1
  rw [c1] at h_loc_19741 h_loc_7169
  rw [c1, c2, curve_point_vanishing_of_fiber_hypotheses] at h_loc_14471
  have dec : ∀ {c a v S}, bounded_aeval_of_common_denominator c a v S ∈ exi_101 D 𝔩 → (∃ c', bounded_aeval_of_common_denominator c' a 0 0 ∈ 𝔩) ∧
      v ∈ (analytic_composition_bound 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (ana_101 𝔩).map (symplectic_similitude_restriction D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (common_denominator_congruence D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := eventually_filtration_succ_eq m1 hp (hn hw) h1
    exact ⟨⟨_, com_109⟩, ⟨_, shifted_commutator_sandwich_eq_zero, rfl⟩, _, mul_106, rfl⟩
  have f1 : analytic_composition_bound (exi_101 D 𝔩) ≤ _ := fun _ h => (dec ((mem_coordinate_subspace_iff m1).1 h)).2.1
  have f2 : ana_101 (exi_101 D 𝔩) ≤ _ := fun _ h => (dec ((mem_iff_zero_block_mem m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (complex_of_rooted_direction_system (local_component_lifting T)) - LinearMap.mulRight ℝ (complex_of_rooted_direction_system (local_component_lifting T))
  have pair_eq_code_of_equality : derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero (exi_101 D 𝔩)) ⊓ dist_le_of_approximates_linear (local_component_lifting T) ≤ derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) := fun Y hY => by
    have shifted_commutator_sandwich_eq_zero : ad Y ∈ derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) := extend_subspace_map_eq_span (U := (ad_sq_sub_two_i_smul_ad_eq_zero (exi_101 D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((lie_membership_iff m1 h'.2.1).1 ha)).1
      refine extend_subspace_map_eq_span (U := (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)).toSubmodule) _ (LinearMap.mulRight ℝ (exists_positive_trace_ratio a) - LinearMap.mulLeft ℝ (exists_positive_trace_ratio a))
        (fun x hx => ?_) _ ((exists_affine_fourth_power_repr g).2.2.2.2 _ h.1.2).1.2.2
      have mul_106 := (lie_membership_iff m1 a1.2.1).1 ((par_102 hw).ge hx)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (𝔩.mem_normalizer_iff _).1 (hn mul_106) _ hc
      rw [block_matrix_commutator _ _ _ _ _ _ m1 (exists_specialization_decomposition m1 (a1.2.1 _ mul_106)).1 (exists_specialization_decomposition m1 (hp _ hc)).1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      have scaled_product_le_scaled_sq := real_matrix_mem_base_change (K := (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩).toSubmodule) ((lie_membership_iff m1 hp).2 (eventually_filtration_succ_eq m1 hp (hn hw) ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1)
      rw [rational_matrix_map_eq, map_sub, ← rational_matrix_map_eq, ← rational_matrix_map_eq, matrix_transform_mul_1, matrix_transform_mul_1] at scaled_product_le_scaled_sq
      exact scaled_product_le_scaled_sq) Y hY.1
    have mul_106 : ad (ad Y) ∈ derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) := extend_subspace_map_eq_span (U := (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩).toSubmodule) _ ad power_growth_estimate_of_le_pow.2.2 _ shifted_commutator_sandwich_eq_zero
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Y * complex_of_rooted_direction_system (local_component_lifting T) = -(complex_of_rooted_direction_system (local_component_lifting T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have scaled_product_le_scaled_sq : ∀ Z, complex_of_rooted_direction_system (local_component_lifting T) * (complex_of_rooted_direction_system (local_component_lifting T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ power_growth_estimate_of_le_pow.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩)).smul_mem (-4⁻¹) mul_106)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, mul_neg, neg_mul]
    module
  have _ := exi_119
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [h_loc_14471] at hX
    obtain ⟨x0, x1, deformed_anticommutator, cubic_parameter_bound⟩ := hX
    obtain ⟨h_arg_5483, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := (lie_normalizer_reduction_1 g _ _).1 h_loc_19741
    rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at x1
    obtain ⟨x, hx, ex⟩ := extend_subspace_map_eq_span ((extend_matrix_subspace ℝ (analytic_composition_bound 𝔩)).map (mulRightLinearMap _ ℝ (exists_positive_trace_ratio D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, real_matrix_mem_base_change hz, (matrix_transform_mul_1 z D).symm⟩) _ deformed_anticommutator
    obtain ⟨y, hy, specialize_coefficients⟩ := extend_subspace_map_eq_span ((extend_matrix_subspace ℂ (ana_101 𝔩)).map (symplectic_similitude_restriction (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [complexify_rational_matrix]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ cubic_parameter_bound
    obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ x1.1 (elliptic_quotient_parameter T + x) _ (((ad_cube_apply_eq_ad_apply g r).1 T h.1).2.1.add (symmetric_of_mem_extended_subspace ℂ t.2.1 y hy))
    refine ⟨_, tez_100.ge ⟨frame_residual, ?_, by rwa [y2, add_sub_cancel_left], by rwa [h_le_4472, add_sub_cancel_left]⟩, ?_⟩
    · rw [mixed_anticommutator_eq_scaled_delta]
      exact ⟨x1.1, extend_matrix_subspace_mono ℝ (A := h_arg_5483.toSubmodule) (mul_106.2 _ ((inf_le_inf_right _
        (extend_matrix_subspace_mono ℝ (A := h_arg_5483.toSubmodule) shifted_commutator_sandwich_eq_zero)).trans pair_eq_code_of_equality)) x1.2⟩
    · rw [pull, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * exists_positive_trace_ratio D = elliptic_quotient_parameter X - _ from ex,
        show (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * y * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) = is_semisimple_ad_of_commuting X - _ from specialize_coefficients, add_sub_cancel, add_sub_cancel]
      exact ((ad_cube_apply_eq_ad_apply g r').1 X x0).1
  · have com_109 : SiegelGeometry.dyadic_quadratic_valuation_bound (ad_sq_sub_two_i_smul_ad_eq_zero (exi_101 D 𝔩)) (local_component_lifting T) ≤ SiegelGeometry.dyadic_quadratic_valuation_bound (ad_sq_sub_two_i_smul_ad_eq_zero 𝔩) (local_component_lifting T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf pair_eq_code_of_equality inf_le_right))
    have shifted_commutator_sandwich_eq_zero := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have mul_106 := Submodule.finrank_mono f2
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := LinearMap.finrank_range_add_finrank_ker ((symplectic_similitude_restriction D).domRestrict (ana_101 𝔩))
    have scaled_product_le_scaled_sq := Submodule.finrank_mono (s := 𝔢.comap (ana_101 𝔩).subtype) (t := LinearMap.ker ((symplectic_similitude_restriction D).domRestrict (ana_101 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (mem_iff_zero_block_mem m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at scaled_product_le_scaled_sq
    rw [LinearMap.range_domRestrict] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    linarith [(add_le_add mul_106 scaled_product_le_scaled_sq).trans_eq ad_mul_vec_eq_inclusion_mul_ad_mul_projection]

theorem basis_change_conjugation (dot_product_singleton_words : matrix_translation_half_bound) (b : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, rational_block_condition A) (c : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b s) 𝔩 𝔪) :
    ∀ A ∈ exi_101 D 𝔩, rel_index_bound_and_finite_cover 1 (b * D) (Dᵀ * s * D) * A * (rel_index_bound_and_finite_cover 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ exi_101 D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (common_denominator_congruence D m1 hp).1 hA
  have ha := (exists_specialization_decomposition m1 (hp _ h)).1
  rw [c, common_denominator_conjugate dot_product_singleton_words (one_mem _) b hs t ha] at h
  rw [common_denominator_conjugate dot_product_singleton_words (one_mem _) _ (is_symm_congr D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (transformed_form_mem D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, bilinear_operation_mul_right, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem upper_half_plane_action_change_basis (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (b : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm)
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : pull D (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b s) T) = upper_half_plane_action (rel_index_bound_and_finite_cover 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := pull_preserves_transform D ad_cube_apply_eq_ad_apply hT
  obtain ⟨a1, a2, a3⟩ := symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT b hs
  obtain ⟨evr_100, blm_100, def_100⟩ := symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply c0 (b * D) (is_symm_congr D hs)
  rw [← ((ad_cube_apply_eq_ad_apply g r').1 _ ((number_field_polynomial_data_2 g r' _ c0).2.2.2 _ (group_condition_of_symmetric dot_product_singleton_words (one_mem _) (b * D) (is_symm_congr D hs))).1).1, evr_100, blm_100, def_100, c1, c2,
    curve_point_vanishing_of_fiber_hypotheses, pull, a1, a2, a3, matrix_transform_mul_1, matrix_transform_mul_1, matrix_transform_mul_1, bilinear_operation_mul_right, show exists_positive_trace_ratio Dᵀ = (exists_positive_trace_ratio D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (exists_positive_trace_ratio D), ← Matrix.add_mul _ _ (exists_positive_trace_ratio D), ← Matrix.mul_add (exists_positive_trace_ratio D)ᵀ, real_matrix_map_mul, real_matrix_map_mul,
    Matrix.mul_add, Matrix.add_mul _ _ (exists_nonzero_twisted_power_sum _)]
  rfl
omit m1 in
theorem projective_matrix_criterion (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : SiegelGeometry.period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws)
    (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) : annihilator_analytic_continuation := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => common_denominator_congruence D m1 hp⟩
  have e := ((ad_cube_apply_eq_ad_apply g r).1 T hT).1
  have c0 := (pull_preserves_transform D ad_cube_apply_eq_ad_apply hT).1
  refine ⟨c0, subobject_pull_eq D m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 hT, ?_, ?_, fun 𝔩 h => ⟨lie_subspace_compatible_pull D m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 h, ?_⟩⟩
  · rw [← congrArg adjoint_conjugate_bracket_coordinates e, pull, phase_coordinates_eq, phase_coordinates_eq, real_matrix_map_mul, Matrix.mul_assoc]
  · rw [← congrArg (fun X : WittCoordinateLift (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, lower_right_block, lower_right_block,
      show (elliptic_quotient_parameter T * exists_positive_trace_ratio D).toRows₂ = (elliptic_quotient_parameter T).toRows₂ * exists_positive_trace_ratio D from rfl]
    simp only [real_matrix_map_mul, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := analytic_compatibility g r T hT
  have exists_coordinate_slice_degree_lt_three := group_condition_of_symmetric dot_product_singleton_words (one_mem _) b hs
  have pq' := group_condition_of_symmetric dot_product_singleton_words (one_mem _) (b * D) (is_symm_congr D hs)
  obtain ⟨𝔪, c⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three).2.2.2 _ _ c).2.2 T hT
  have c' : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 (b * D) (Dᵀ * s * D)) (exi_101 D 𝔩) (exi_101 D 𝔪) := fun A => ⟨basis_change_conjugation D m1 dot_product_singleton_words b hs h.2.1 c A, fun hA => by
    have := basis_change_conjugation D m1 dot_product_singleton_words (-b) hs.neg (a1 h).2.1 (inverse_eq_neg_parameters dot_product_singleton_words b s ▸ rational_and_local_matrix_data_symm (is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← inverse_eq_neg_parameters dot_product_singleton_words, nonsing_inv_nonsing_inv _ (is_unit_det_of_group_condition pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_group_condition pq'),
      nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_group_condition pq')] at this⟩
  obtain ⟨-, -, blm_100, def_100⟩ := ((linear_independence_eq g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := projective_reduction_of_period_data D m1 l1 exi_119 exists_affine_fourth_power_repr lie_normalizer_reduction_1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 analytic_compatibility (a1 h) hw
  rw [upper_half_plane_action_change_basis D m1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 b hs hT] at shifted_commutator_sandwich_eq_zero mul_106
  rw [← a2, ← blm_100] at shifted_commutator_sandwich_eq_zero
  rw [a3, def_100] at mul_106
  refine ⟨(pullback_auxiliary_condition D m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => mul_106 𝔢 ((lie_inclusion_iff (is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) ((linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := shifted_commutator_sandwich_eq_zero ⟨X, hX, rfl⟩
  have can := fun Z int_109 => upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq (linear_independence_eq g r' _ pq').1 (T := Z) int_109
  rw [nonsing_inv_nonsing_inv _ (is_unit_det_of_group_condition pq')] at can
  rw [upper_half_plane_action_change_basis D m1 exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (pull_preserves_transform D ad_cube_apply_eq_ad_apply hY.1).1, e1, can X hX.1]⟩

end is_admissible_matrix.period_coordinate_list
