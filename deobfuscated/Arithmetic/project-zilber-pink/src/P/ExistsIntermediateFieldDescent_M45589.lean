import P.MatrixLatticeOfCoprimeLevel_M53761
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def exi_145 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : upper_half_plane_relation g R →ₗ[R] upper_half_plane_relation g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem affine_subgroup_product_formula {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : upper_half_plane_relation g R) : exi_145 f A = (exi_102 R f)ᵀ * A * exi_102 R f := by
  rw [mul_selection_matrix, transpose_inclusion_mul]; rfl
theorem descent_up {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : upper_half_plane_relation g₀ R) :
    exi_145 f (up f A) = A := (affine_subgroup_product_formula _ _).trans (matrix_denominator_of_inverse hf A)
theorem descent_transpose_action {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : upper_half_plane_relation g R) (v : is_admissible_matrix.is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    exi_145 (ih r f) (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator c (exi_145 f a) ((exi_102 R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (spe_100 g₀ r x) = spe_100 g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [spe_100, ih]
  have w : ((exi_102 R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← mul_selection_matrix, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, commute_symplectic_form]
  ext x y
  obtain ⟨x, rfl⟩ := (spe_100 g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (spe_100 g₀ r).surjective y
  change bounded_aeval_of_common_denominator c a v S _ _ = _
  rw [e, e, bounded_aeval_of_common_denominator, bounded_aeval_of_common_denominator, specialize_block_matrix, specialize_block_matrix, w, transpose_inclusion_mul]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem evaluation_descent {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : upper_half_plane_relation g₁ R) (v : is_admissible_matrix.is_projective_tensor_power g₁ r R) (S : IteratedIdealBounds r R) : exi_145 (ih r f) (up (ih r h) (bounded_aeval_of_common_denominator c a v S)) = bounded_aeval_of_common_denominator c 0 0 S := by
  rw [embed_block_matrix, descent_transpose_action, affine_subgroup_product_formula, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_mul_eq_zero d]
  simp
theorem complexify_matrix_descent (f : Fin g₀ → Fin g) (A : upper_half_plane_relation g ℚ) : exi_145 f (is_admissible_matrix.toC A) = is_admissible_matrix.toC (exi_145 f A) := rfl
theorem map_block_parameter (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_admissible_matrix.is_projective_tensor_power g r ℂ) (S : IteratedIdealBounds r ℂ) :
    (bounded_aeval_of_common_denominator c a v S).map l = bounded_aeval_of_common_denominator (l c) (a.map l) (v.map l) (S.map l) := map_block_construction_1 c a v S l.toAddMonoidHom
theorem complexify_block_matrix_2 (c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    is_admissible_matrix.toC (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator (c : ℂ) (arithmetic_analytic_parametrization_base_change ℂ a) (arithmetic_analytic_parametrization_base_change ℂ v) (arithmetic_analytic_parametrization_base_change ℂ S) := map_block_construction_1 c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem symmetric_of_mem_extended_subspace {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : OrthogonalMatrixSplitting 𝔲) {S : IteratedIdealBounds r K} (x : S ∈ extend_matrix_subspace K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem extend_matrix_subspace_mono {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : extend_matrix_subspace K U ≤ extend_matrix_subspace K V :=
  Submodule.span_mono (Set.image_mono h)
theorem zmod_cast_ne_of_lt_seven (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem cast_add_ne_extended_index {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using zmod_cast_ne_of_lt_seven _ _

section
variable (E : Ext)
include E
theorem exists_generated_affine_relation {𝔲 : Sub r} {A : upper_half_plane_relation (g + r) ℚ} : A ∈ bounded_doubled_coordinates g 𝔲 ↔ ∃ S ∈ 𝔲, A = bounded_aeval_of_common_denominator 0 0 0 S := (E.scaled_det_eq_of_mem_span.1 g r).2.2.1 𝔲 A
theorem exists_block_representation_1 {𝔲 : Sub r} {Y : upper_half_plane_relation (g + r) ℂ} : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔲) ↔ ∃ S ∈ extend_matrix_subspace ℂ 𝔲, Y = bounded_aeval_of_common_denominator 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => mem_complexification_iff.2 fun l => (exists_generated_affine_relation E).2 ⟨_, mem_complex_span_iff_forall_linear_map.1 x l, by rw [e, map_block_parameter]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (exists_generated_affine_relation E).1 a
    exact ⟨_, map_mem_matrix_span s, by rw [complexify_block_matrix_2]; simp⟩
  | zero => exact ⟨0, zero_mem _, (denominator_at_zero E.scaled_det_eq_of_mem_span.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [block_matrix_add _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [smul_bounded_aeval _ _ _ _ _ E.scaled_det_eq_of_mem_span.1]⟩
theorem shift {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) : T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r ∧
    local_component_lifting (T + idempotent_glue_mul g S) = local_component_lifting T ∧ elliptic_quotient_parameter (T + idempotent_glue_mul g S) = elliptic_quotient_parameter T ∧ is_semisimple_ad_of_commuting (T + idempotent_glue_mul g S) = is_semisimple_ad_of_commuting T + S ∧
    transfer_invariant_valuation_predicate (T + idempotent_glue_mul g S) = transfer_invariant_valuation_predicate T + bounded_aeval_of_common_denominator 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -⟩ := E.scaled_det_eq_of_mem_span
  obtain ⟨-, a, -, b⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(number_field_polynomial_data_2 g r _ c).2.2.1, (number_field_polynomial_data_2 g r T hT).2.2.1, block_matrix_add _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem specialize_of_kernel_inclusion {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) :
    ∃ X ∈ theta_coordinate_value_pow_four_transform g r, transfer_invariant_valuation_predicate X = transfer_invariant_valuation_predicate T + bounded_aeval_of_common_denominator 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem exists_symmetric_transfer {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ v S, S.IsSymm ∧ transfer_invariant_valuation_predicate T = bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) v S ∧
    transfer_invariant_valuation_predicate T - I • is_admissible_matrix.toC (quotient_curve_label g r) = bounded_aeval_of_common_denominator 0 (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) v S := by
  obtain ⟨m1, -, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -⟩ := E.scaled_det_eq_of_mem_span
  refine ⟨_, _, ?_, (number_field_polynomial_data_2 g r T hT).2.2.1, ?_⟩
  · exact (((ad_cube_apply_eq_ad_apply g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(number_field_polynomial_data_2 g r T hT).2.2.1, quotient_curve_label, complexify_block_matrix_2, smul_bounded_aeval _ _ _ _ _ m1, has_complexity_bound_subring _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {L : Sub r} (t : IndicatorDecomposition 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : upper_half_plane_relation (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S := ((E.scaled_det_eq_of_mem_span.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem mem_zero_block_iff {A : upper_half_plane_relation (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem up_mem_complex_span {T : WittCoordinateLift (g + r)} (h : is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T) :
    transfer_invariant_valuation_predicate T - I • is_admissible_matrix.toC (quotient_curve_label g r) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (mk false 𝔨 B L) := mem_complexification_iff.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := exists_symmetric_transfer E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (mem_complexification_iff.1 h.2.2 l)
  rw [a, map_block_parameter, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1] at e
  rw [b, map_block_parameter, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (mem_zero_block_iff E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem lie_index_condition_of_disjoint {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    lie_index_condition f (lie_pushforward (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, mixed_anticommutator_eq_scaled_delta, rfl⟩ := (mem_lie_pushforward_iff (inj_of_index_embedding hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mem_zero_block_iff E t).1 mixed_anticommutator_eq_scaled_delta
  have k : ArithmeticAnalyticParametrization 0 (bounded_aeval_of_common_denominator 0 a v S) := by simpa using analytic_parametrization_block 0 a v S E.scaled_det_eq_of_mem_span.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.scaled_det_eq_of_mem_span.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) galois_equivariant_correspondence_growth.G.zero_family_of_tendsto_at_top
  rw [relation_sum_vanishes_iff, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨arithmetic_parametrization_up hh k, (mem_lie_pushforward_iff (inj_of_index_embedding hh)).2 ⟨_, (mem_zero_block_iff E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, transpose_mul_eq_zero (cast_add_ne_extended_index d)],
    by simp [up, Matrix.mul_assoc, transpose_mul_eq_zero fun x y => (cast_add_ne_extended_index d y x).symm]⟩
  rw [mul_up_eq_up_mul (convex_parametrization_of_injective hh), up_mul_projection (convex_parametrization_of_injective hh), ← frobenius_scaling_estimate, add_comm (eventually_bounded_family_relation_of_mem_adjoin g r ℚ * _)]
  simpa [bilinear_operation_bound] using congrArg (up (ih r h)) b
theorem descent_mem_subspace {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : upper_half_plane_relation (G + r) ℂ} (y : n ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (lie_pushforward (ih r h) (mk false 𝔨 B L))) : exi_145 (ih r f) n ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g₀ L) :=
  image_complex_span_mem (exi_145 (ih r f)) (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (mem_lie_pushforward_iff (inj_of_index_embedding hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (mem_zero_block_iff E t).1 y
    rw [complexify_matrix_descent, evaluation_descent d]
    exact base_change_mem_complex_lie ((exists_generated_affine_relation E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem finite_index_span_of_submodule_condition {N : ℕ} (t : bounded_lie_submodule_condition N 𝔨 B L) : finite_index_span_condition (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mem_zero_block_iff E t.1).1 x0
  let φ : (upper_half_plane_relation g ℚ × is_admissible_matrix.is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ) →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ := ⟨⟨fun p => bounded_aeval_of_common_denominator 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [block_matrix_add _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1]⟩, fun c p => by simp [smul_bounded_aeval _ _ _ _ _ E.scaled_det_eq_of_mem_span.1]⟩
  have key : ∀ (a : upper_half_plane_relation g ℤ) (v : is_admissible_matrix.is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : upper_half_plane_relation (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        bounded_aeval_of_common_denominator 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha wed_100 hS => by
    refine ⟨reindex (spe_100 g r) (spe_100 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
      obtain ⟨y, rfl⟩ := (spe_100 g r).surjective y
      simp only [bounded_aeval_of_common_denominator, specialize_block_matrix, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, wed_100, hS]
  have e : bounded_aeval_of_common_denominator 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (span_scalar_tower (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (span_scalar_tower (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (span_scalar_tower (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_zero_block_iff E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_zero_block_iff E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_zero_block_iff E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end is_admissible_matrix.PointedDifferentialAlgebra
