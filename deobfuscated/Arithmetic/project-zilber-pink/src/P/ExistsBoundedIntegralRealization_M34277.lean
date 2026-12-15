import P.ValuationComparisonOfLinearForms_M96277
import P.MapAevalEqZeroOfKerLe_M17883

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.lie_trace_nondegeneracy
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mem_complex_span_iff_forall_linear_map {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ extend_matrix_subspace ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := exponential_coordinate_list.exists_finite_eval_expansion
theorem mem_complexification_iff {G : ℕ} {𝔩 : Lie G} {Y : upper_half_plane_relation G ℂ} : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_complex_span_iff_forall_linear_map (U := 𝔩.toSubmodule)
theorem map_base_change_mul {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : upper_half_plane_relation G ℚ) (Y : upper_half_plane_relation G ℂ) : (is_admissible_matrix.toC A * Y).map l = A * Y.map l :=
  exponential_coordinate_list.map_rational_matrix_mul_2 l A Y
theorem map_mul_base_change {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : upper_half_plane_relation G ℚ) (Y : upper_half_plane_relation G ℂ) : (Y * is_admissible_matrix.toC A).map l = Y.map l * A :=
  exponential_coordinate_list.map_mul_rational_matrix l Y A
theorem map_commutator_1 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : upper_half_plane_relation G ℚ) (Y : upper_half_plane_relation G ℂ) :
    (Y * is_admissible_matrix.toC A - is_admissible_matrix.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← map_base_change_mul, ← map_mul_base_change]
  ext; simp
theorem map_symplectic_matrix_1 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem finite_span_of_bounded_images {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : upper_half_plane_relation G R} (h : PlaceSpecialization A) :
    PlaceSpecialization (A.map f) := by
  have := congrArg (fun B : upper_half_plane_relation G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, map_symplectic_matrix_1, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem map_place_specialization {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : upper_half_plane_relation G ℂ} (h : PlaceSpecialization Y) : PlaceSpecialization (Y.map l) := by
  have e : J (Fin G) ℂ = is_admissible_matrix.toC (J (Fin G) ℚ) := (map_symplectic_matrix_1 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : upper_half_plane_relation G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, map_base_change_mul, map_mul_base_change, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def exists_bounded_integral_realization (g r : ℕ) : Lie (g + r) where
  carrier := {A | rational_block_condition A}
  zero_mem' := ⟨by simp [PlaceSpecialization], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold PlaceSpecialization at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold PlaceSpecialization at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold PlaceSpecialization at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem lie_block_matrix_formula {R : Type} [Field R] (S : IteratedIdealBounds r R) : bounded_aeval_of_common_denominator (0 : R) 0 (0 : is_projective_tensor_power g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  simp only [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [spe_100]
theorem map_block_construction_1 {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : IteratedIdealBounds r R) :
    (bounded_aeval_of_common_denominator (0 : R) 0 (0 : is_projective_tensor_power g r R) S).map f = bounded_aeval_of_common_denominator (0 : R') 0 (0 : is_projective_tensor_power g r R') (S.map f) := by
  rw [lie_block_matrix_formula, lie_block_matrix_formula]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem aeval_map_subtype_rename {G : ℕ} (T S : WittCoordinateLift G) : derivation_to_triples T * (fromBlocks 0 S 0 0 : upper_half_plane_relation G ℂ) * stacked_period_matrix T = S := by
  simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem period_product_symmetric {G : ℕ} {T : WittCoordinateLift G} (hT : T.IsSymm) {A : upper_half_plane_relation G ℂ} (h : PlaceSpecialization A) : (derivation_to_triples T * A * stacked_period_matrix T).IsSymm := by
  have e : derivation_to_triples T = (stacked_period_matrix T)ᵀ * J (Fin G) ℂ := by
    simp [derivation_to_triples, stacked_period_matrix, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def rational_matrix_submodule (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def witt_coordinate_inclusion (g r : ℕ) : WittCoordinateLift r →ₗ[ℂ] WittCoordinateLift (g + r) where
  toFun := idempotent_glue_mul g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_glue_mul]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_glue_mul]

theorem symmetric_matrix_dimension_1 {T : WittCoordinateLift (g + r)} (hT : T.IsSymm) : dyadic_quadratic_valuation_bound (exists_bounded_integral_realization g r) T = (g + r) * (g + r + 1) / 2 := by
  refine exponential_coordinate_list.finrank_symmetric_matrices _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact period_product_symmetric hT (finite_span_of_bounded_images (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ extend_matrix_subspace ℂ (rational_matrix_submodule (g + r)) := mem_complex_span_iff_forall_linear_map.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [PlaceSpecialization, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [is_admissible_matrix.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), aeval_map_subtype_rename]

theorem intersection_dimension_formula (m1 : block_coordinate_linearity_and_recovery) (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) : dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : IteratedIdealBounds r ℚ, (derivation_to_triples T * (is_admissible_matrix.toC (bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℚ) S) : upper_half_plane_relation (g + r) ℂ) : Matrix (Fin (g + r)) (power_series_order_ideal (g + r)) ℂ) * stacked_period_matrix T =
      witt_coordinate_inclusion g r (S.map Rat.cast) := fun S => by
    rw [is_admissible_matrix.toC, map_block_construction_1 _ Rat.cast_zero, lie_block_matrix_formula, aeval_map_subtype_rename]; rfl
  have e : (fun A : upper_half_plane_relation (g + r) ℚ => (derivation_to_triples T * is_admissible_matrix.toC A : Matrix (Fin (g + r)) (power_series_order_ideal (g + r)) ℂ) * stacked_period_matrix T) '' (bounded_doubled_coordinates g 𝔲 : Set (upper_half_plane_relation (g + r) ℚ)) =
      witt_coordinate_inclusion g r '' ((fun A : IteratedIdealBounds r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (IteratedIdealBounds r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (witt_coordinate_inclusion g r) := fun S S' h => by
    ext i j
    simpa [witt_coordinate_inclusion, idempotent_glue_mul] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [dyadic_quadratic_valuation_bound, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact exponential_coordinate_list.finrank_scalar_extension 𝔲
theorem exists_block_representation_1 (m1 : block_coordinate_linearity_and_recovery) (𝔲 : Sub r) (Y : upper_half_plane_relation (g + r) ℂ) :
    Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔲) ↔ ∃ S ∈ extend_matrix_subspace ℂ 𝔲, Y = bounded_aeval_of_common_denominator 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : IteratedIdealBounds r ℂ), bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S + t • bounded_aeval_of_common_denominator 0 0 0 S' = bounded_aeval_of_common_denominator 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : bounded_aeval_of_common_denominator (0 : ℂ) 0 (0 : is_projective_tensor_power g r ℂ) 0 = 0 := by rw [lie_block_matrix_formula]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, map_block_construction_1 _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact mem_complexification_iff.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, mem_complex_span_iff_forall_linear_map.1 hS l, map_block_construction_1 _ (map_zero l) S⟩

theorem mem_sinf_lie_iff {G : ℕ} {𝒮 : Set (Lie G)} {A : upper_half_plane_relation G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem analytic_continuity_of_continuation_1 (l1 : coefficientNorm_1) (m1 : block_coordinate_linearity_and_recovery) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) : analytic_continuity_condition_1 := by
  intro g r
  have span_products_eq_prod_span : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) := fun T hT => finite_span_of_bounded_images ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, transfer_invariant_valuation_predicate T ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (exists_bounded_integral_realization g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (transfer_invariant_valuation_predicate T) I).2 ⟨_, _, _, span_products_eq_prod_span T hT,
      ((((ad_cube_apply_eq_ad_apply g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (number_field_polynomial_data_2 g r T hT).2.2.1⟩
    refine mem_complexification_iff.2 fun l => ⟨map_place_specialization l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ witt_coordinate_locus 𝔥 ↔ T ∈ theta_coordinate_value_pow_four_transform g r ∧ transfer_invariant_valuation_predicate T ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((number_field_polynomial_data_2 g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((number_field_polynomial_data_2 g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 → Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔨 := fun h _ y =>
    mem_complexification_iff.2 fun l => h (mem_complexification_iff.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨exists_bounded_integral_realization g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, symmetric_matrix_dimension_1 hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, mem_complexification_iff, mem_sinf_lie_iff]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, transfer_invariant_valuation_predicate T ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 → is_admissible_matrix.subobject_of_weighted_submodule T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have exists_congruent_lift_of_small_coordinates : transfer_invariant_valuation_predicate T ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule T) := mem_complexification_iff.2 fun l => mem_sinf_lie_iff.2 fun 𝔥 h => mem_complexification_iff.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, exists_congruent_lift_of_small_coordinates⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => mem_complexification_iff.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (mem_complexification_iff.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => mem_complexification_iff.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ exists_bounded_integral_realization g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [map_commutator_1]; exact 𝔥.lie_mem (mem_complexification_iff.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => map_commutator_1 l A _ ▸ mem_complexification_iff.1 (n.2.2 A hA) l
  · rw [map_commutator_1]; exact (𝔩.mem_normalizer_iff _).1 (n (mem_complexification_iff.1 exists_congruent_lift_of_small_coordinates l)) A hA
  · exact mem_complexification_iff.2 fun l => ⟨mem_complexification_iff.1 ((md' _ _).1 h).2 l, mem_complexification_iff.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => mem_complexification_iff.2 fun l => ⟨mem_complexification_iff.1 a l, mem_complexification_iff.1 (gp T' h') l⟩⟩
  have up : bounded_doubled_coordinates g 𝔲 ≤ exists_bounded_integral_realization g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [PlaceSpecialization], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : upper_half_plane_relation g ℂ) (v v' : is_projective_tensor_power g r ℂ) (S S' : IteratedIdealBounds r ℂ),
      bounded_aeval_of_common_denominator I a v S - bounded_aeval_of_common_denominator I a' v' S' = bounded_aeval_of_common_denominator 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, transpose_mul_form_eq_form_mul⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left exists_congruent_lift_of_small_coordinates⟩, ⟨hT, up, fun A hA => ?_⟩,
    intersection_dimension_formula m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [is_admissible_matrix.toC, map_block_construction_1 _ Rat.cast_zero, (number_field_polynomial_data_2 g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (span_products_eq_prod_span T hT) (by simp [PlaceSpecialization])]
    exact (exists_block_representation_1 m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [bilinear_operation_bound]⟩
  · obtain ⟨S, hS, e⟩ := (exists_block_representation_1 m1 𝔲 _).1 h
    rw [(number_field_polynomial_data_2 g r T hT).2.2.1, (number_field_polynomial_data_2 g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, spe_100⟩ := e
    have t1 : local_component_lifting T' = local_component_lifting T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : elliptic_quotient_parameter T' = elliptic_quotient_parameter T := by
      ext i j
      simpa [exists_nonzero_twisted_power_sum] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at spe_100
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [transpose_mul_form_eq_form_mul, ← spe_100, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((ad_cube_apply_eq_ad_apply g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (mem_complex_span_iff_forall_linear_map.1 hS l)).apply i j)
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ (p2.add hs)
    rw [← transpose_mul_form_eq_form_mul] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data
    refine ⟨bracket_quadratic_form_le, (exists_block_representation_1 m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(number_field_polynomial_data_2 g r T hT).2.2.1, (number_field_polynomial_data_2 g r _ bracket_quadratic_form_le).2.2.1, sub, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem module_condition_of_valuation_growth : ValuationGrowthHypotheses → is_admissible_matrix.block_coordinate_linearity_and_recovery → is_admissible_matrix.matrix_translation_half_bound → is_admissible_matrix.exists_action_period_matrix_bound → is_admissible_matrix.upper_half_plane_action_laws → is_admissible_matrix.analytic_continuity_condition_1 :=
  fun G m1 _ ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 => analytic_continuity_of_continuation_1 G.f.coefficient_norm_1 m1 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2

end is_admissible_matrix.lie_trace_nondegeneracy
