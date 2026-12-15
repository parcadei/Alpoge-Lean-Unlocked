import P.DistLeOfRareResidueError_M28198
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem specialize_block_matrix (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (v' : Matrix (Fin r) (power_series_order_ideal g) R) (S c d : IteratedIdealBounds r R) (x y) :
    eval_sum_elim_eq_algebra_map_mul a v v' S c d (spe_100 g r x) (spe_100 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def submatrix_linear_map (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev relation_witness_weight (R : Type) [CommRing R] : upper_half_plane_relation (g + r) R →ₗ[R] upper_half_plane_relation g R := submatrix_linear_map R (fun i => spe_100 g r (.inl i)) fun i => spe_100 g r (.inl i)
abbrev relation_term_family (R : Type) [CommRing R] : upper_half_plane_relation (g + r) R →ₗ[R] is_projective_tensor_power g r R :=
  submatrix_linear_map R (fun i => spe_100 g r (.inl i)) fun j => spe_100 g r (.inr (.inr j))
abbrev lower_block_projection_1 (R : Type) [CommRing R] : upper_half_plane_relation (g + r) R →ₗ[R] IteratedIdealBounds r R :=
  submatrix_linear_map R (fun i => spe_100 g r (.inr (.inl i))) fun j => spe_100 g r (.inr (.inr j))
variable (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R)
theorem witness_weight_eq : relation_witness_weight R (bounded_aeval_of_common_denominator c a v S) = a := Matrix.ext fun _ _ => specialize_block_matrix ..
theorem lie_block_vector_projection : relation_term_family R (bounded_aeval_of_common_denominator c a v S) = v := Matrix.ext fun _ _ => specialize_block_matrix ..
theorem lie_block_lower_projection : lower_block_projection_1 R (bounded_aeval_of_common_denominator c a v S) = S := Matrix.ext fun _ _ => specialize_block_matrix ..
theorem diagonal_entry_eq_const (j : Fin r) : bounded_aeval_of_common_denominator c a v S (spe_100 g r (.inr (.inr j))) (spe_100 g r (.inr (.inr j))) = c :=
  (specialize_block_matrix ..).trans (by simp)
def tensor_power_pairing (R : Type) [Field R] : is_projective_tensor_power g r R →ₗ[R] is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem block_sum_eq_reindex_1 : bilinear_operation_bound v v' = tensor_power_pairing R v v' := rfl
theorem bilinear_operation_skew : bilinear_operation_bound v v' = -bilinear_operation_bound v' v := (neg_sub _ _).symm
theorem bilinear_self_eq_zero : tensor_power_pairing R v v = 0 := sub_self _
theorem pairing_eq_zero_of_orthogonal : bilinear_operation_bound v 0 = 0 := (tensor_power_pairing R v).map_zero
theorem tensor_pairing_zero_left : bilinear_operation_bound 0 v = 0 := by rw [bilinear_operation_skew, pairing_eq_zero_of_orthogonal, neg_zero]
theorem zero_family_of_tendsto_at_top : PlaceSpecialization (0 : upper_half_plane_relation g R) := by simp [PlaceSpecialization]
variable (m1 : block_coordinate_linearity_and_recovery)
include m1
theorem parameters_eq_of_evaluation_eq : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem block_matrix_add : bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem has_complexity_bound_subring : bounded_aeval_of_common_denominator c a v S - bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem denominator_at_zero : bounded_aeval_of_common_denominator (0 : R) 0 (0 : is_projective_tensor_power g r R) 0 = 0 := by
  simpa only [sub_self] using (has_complexity_bound_subring (0 : R) 0 0 0 (0 : is_projective_tensor_power g r R) 0 0 0 m1).symm
theorem smul_bounded_aeval : c' • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, denominator_at_zero m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem transpose_bilinear_operation : (bilinear_operation_bound v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem block_matrix_commutator (h : PlaceSpecialization a) (h' : PlaceSpecialization a') : ⁅bounded_aeval_of_common_denominator c a v S, bounded_aeval_of_common_denominator c' a' v' S'⁆ =
    bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def assemble_block_linear_map (R : Type) [Field R] (m1 : block_coordinate_linearity_and_recovery) : (R × upper_half_plane_relation g R × is_projective_tensor_power g r R × IteratedIdealBounds r R) →ₗ[R] upper_half_plane_relation (g + r) R where
  toFun x := bounded_aeval_of_common_denominator x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (block_matrix_add _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (smul_bounded_aeval _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : upper_half_plane_relation G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem conjugation_commutator (h : IsUnit α.det) (A B : upper_half_plane_relation G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem conjugation_inverse_cancel (h : IsUnit α.det) (A : upper_half_plane_relation G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def lie_expression_transform (α : upper_half_plane_relation G ℚ) : upper_half_plane_relation G ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem exists_rational_local_matrix_data (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, RationalAndLocalMatrixData α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (lie_expression_transform α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (conjugation_commutator h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem rational_and_local_matrix_data_symm (h : IsUnit α.det) (c : RationalAndLocalMatrixData α 𝔩 𝔪) : RationalAndLocalMatrixData α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, conjugation_inverse_cancel h]
theorem exists_local_matrix_data_1 (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, RationalAndLocalMatrixData α 𝔩 𝔪 :=
  (exists_rational_local_matrix_data (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ rational_and_local_matrix_data_symm (isUnit_nonsing_inv_det _ h) c
theorem local_matrix_data_trans (c : RationalAndLocalMatrixData α 𝔩 𝔪) (c' : RationalAndLocalMatrixData β 𝔪 𝔫) : RationalAndLocalMatrixData (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem normalizer_inter_integral_realization (h : IsUnit α.det) (c : RationalAndLocalMatrixData α 𝔩 𝔪) : RationalAndLocalMatrixData α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← conjugation_inverse_cancel h B, ← conjugation_commutator h, ← c]
    exact hA _ ((c _).2 (by rwa [conjugation_inverse_cancel h]))
  · rw [c, conjugation_commutator h]
    exact hA _ ((c _).1 hB)
theorem lie_inclusion_iff {h_arg_6425 h_arg_1812 : Lie G} (h : IsUnit α.det) (c : RationalAndLocalMatrixData α 𝔩 𝔪) (c' : RationalAndLocalMatrixData α h_arg_6425 h_arg_1812) : 𝔩 ≤ h_arg_6425 ↔ 𝔪 ≤ h_arg_1812 :=
  ⟨fun hl B hB => by
    rw [← conjugation_inverse_cancel h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem inverse_matrix_mul_self (γ : GermExpressionBound G) : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (matrix_extension_mul ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem is_unit_det_of_group_condition {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : block_coordinate_linearity_and_recovery) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : upper_half_plane_relation g ℚ} {v : is_projective_tensor_power g r ℚ} {S : IteratedIdealBounds r ℚ}
include m1
theorem theta_elimination_iff {A : upper_half_plane_relation (g + r) ℚ} : rational_block_condition A ↔ ∃ c a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem exists_specialization_decomposition (h : rational_block_condition (bounded_aeval_of_common_denominator c a v S)) : PlaceSpecialization a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (theta_elimination_iff m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem mem_coordinate_subspace_iff : v ∈ analytic_composition_bound 𝔨 ↔ bounded_aeval_of_common_denominator 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (assemble_block_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem mem_iff_zero_block_mem : S ∈ ana_101 𝔨 ↔ bounded_aeval_of_common_denominator 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (assemble_block_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem lie_membership_iff (hp : ∀ A ∈ 𝔨, rational_block_condition A) : a ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔨 ↔ bounded_aeval_of_common_denominator 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (assemble_block_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅bounded_aeval_of_common_denominator 0 x 0 0, bounded_aeval_of_common_denominator 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [block_matrix_commutator _ _ _ _ _ _ m1 (exists_specialization_decomposition m1 (hp (bounded_aeval_of_common_denominator 0 x 0 0) hx)).1 (exists_specialization_decomposition m1 (hp (bounded_aeval_of_common_denominator 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, pairing_eq_zero_of_orthogonal] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem eventually_filtration_succ_eq (hp : ∀ A ∈ 𝔨, rational_block_condition A) (hw : quotient_curve_label g r ∈ 𝔨.normalizer) (h : bounded_aeval_of_common_denominator c a v S ∈ 𝔨) :
    bounded_aeval_of_common_denominator c a 0 0 ∈ 𝔨 ∧ v ∈ analytic_composition_bound 𝔨 ∧ S ∈ ana_101 𝔨 := by
  have key : ∀ c a v S, bounded_aeval_of_common_denominator c a v S ∈ 𝔨 → bounded_aeval_of_common_denominator 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [quotient_curve_label, block_matrix_commutator _ _ _ _ _ _ m1 (exists_specialization_decomposition m1 (hp _ h)).1 zero_family_of_tendsto_at_top] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, pairing_eq_zero_of_orthogonal, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((mem_iff_zero_block_mem m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((mem_iff_zero_block_mem m1).1 h4)
  simp only [has_complexity_bound_subring _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (mem_coordinate_subspace_iff m1).2 h3, h4⟩
theorem denominator_mem_bounded_indices (h : bounded_aeval_of_common_denominator c a 0 0 ∈ 𝔨) (wed_100 : v ∈ analytic_composition_bound 𝔨) (hS : S ∈ ana_101 𝔨) : bounded_aeval_of_common_denominator c a v S ∈ 𝔨 := by
  simpa only [block_matrix_add _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((mem_coordinate_subspace_iff m1).1 wed_100)) ((mem_iff_zero_block_mem m1).1 hS)
def block_submodule (p : Submodule ℚ ℚ) (q : Submodule ℚ (upper_half_plane_relation g ℚ)) (s : Submodule ℚ (is_projective_tensor_power g r ℚ)) : Submodule ℚ (upper_half_plane_relation (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (assemble_block_linear_map ℚ m1)
theorem mem_submodule_iff_exists {p q s} {A : upper_half_plane_relation (g + r) ℚ} : A ∈ block_submodule m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, bounded_aeval_of_common_denominator c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (dot_product_singleton_words : matrix_translation_half_bound) {γ : upper_half_plane_relation g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm)
include dot_product_singleton_words hγ hs
omit m1 in
theorem group_condition_of_symmetric : map_matrix_projector_formulas (rel_index_bound_and_finite_cover γ b s) := (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem common_denominator_conjugate (c : ℚ) (ha : PlaceSpecialization a) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) : rel_index_bound_and_finite_cover γ b s * bounded_aeval_of_common_denominator c a v S * (rel_index_bound_and_finite_cover γ b s)⁻¹ =
    bounded_aeval_of_common_denominator c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + bilinear_operation_bound b (γ * v) - (2 : ℚ)⁻¹ • bilinear_operation_bound b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((dot_product_singleton_words g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words hγ b hs))]
omit m1 in
theorem affine_matrix_action_formula (c : ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) : rel_index_bound_and_finite_cover γ b s * bounded_aeval_of_common_denominator c 0 v S * (rel_index_bound_and_finite_cover γ b s)⁻¹ =
    bounded_aeval_of_common_denominator c 0 (γ * v + c • b) (S + bilinear_operation_bound b (γ * v) + (2 * c) • s) := by
  simp only [common_denominator_conjugate dot_product_singleton_words hγ b hs c zero_family_of_tendsto_at_top, Matrix.mul_zero, Matrix.zero_mul, sub_zero, pairing_eq_zero_of_orthogonal, smul_zero]
theorem adjoin_generator_comparison (hp : ∀ A ∈ 𝔨, rational_block_condition A) (exists_alg_equiv_of_fixed_values : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover γ b s) 𝔨 𝔪) (h : bounded_aeval_of_common_denominator c a v S ∈ 𝔪) : ∃ v' S',
    bounded_aeval_of_common_denominator c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ bounded_aeval_of_common_denominator c (γ⁻¹ * a * γ) v' S' = (rel_index_bound_and_finite_cover γ b s)⁻¹ * bounded_aeval_of_common_denominator c a v S * rel_index_bound_and_finite_cover γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (exists_alg_equiv_of_fixed_values ((rel_index_bound_and_finite_cover γ b s)⁻¹ * bounded_aeval_of_common_denominator c a v S * rel_index_bound_and_finite_cover γ b s)).2 (by rwa [conjugation_inverse_cancel hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (theta_elimination_iff m1).1 (hp _ h1)
  have e1 := conjugation_inverse_cancel hu (bounded_aeval_of_common_denominator c a v S)
  rw [e, common_denominator_conjugate dot_product_singleton_words hγ b hs c' h2] at e1
  have e2 : bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator c a' v' S' :=
    (parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).2 ⟨((parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have spe_100 := conjugation_inverse_cancel hu (bounded_aeval_of_common_denominator c a v S)
  rw [e, e2, common_denominator_conjugate dot_product_singleton_words hγ b hs c h2, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1] at spe_100
  obtain ⟨-, a1, a2, a3⟩ := spe_100
  have le_one_sub_inv_mul : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [le_one_sub_inv_mul]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, pairing_eq_zero_of_orthogonal, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, pairing_eq_zero_of_orthogonal, add_zero] at a3

end is_admissible_matrix.period_coordinate_list
