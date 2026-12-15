import P.TransformBoundOfContinuation_M40031
import P.BlockSumMul_M49136
import P.MapAevalEqZeroOfKerLe_M17883
import P.IsTermOrderedIsoMulInv_M39530
import P.CoeffMulSubExtremesMem_M79402

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.small_range_lie_subspace_laws
open Matrix Complex SiegelGeometry is_admissible_matrix.LT.ComplexMatrices
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem matrix_ext_of_eval_eq {M N : upper_half_plane_relation ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (sum_order_index_equiv g₁ r₁ g r u) (sum_order_index_equiv g₁ r₁ g r v) = N (sum_order_index_equiv g₁ r₁ g r u) (sum_order_index_equiv g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : upper_half_plane_relation (g₁ + r₁) R) (B B' : upper_half_plane_relation (g + r) R)
theorem pair_map_add : sum_root_multiplicity_eq_degree A B + sum_root_multiplicity_eq_degree A' B' = sum_root_multiplicity_eq_degree (A + A') (B + B') := matrix_ext_of_eval_eq fun u v => by
  simp only [Matrix.add_apply, reindex_block_diagonal_apply_1]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem block_matrix_sub : sum_root_multiplicity_eq_degree A B - sum_root_multiplicity_eq_degree A' B' = sum_root_multiplicity_eq_degree (A - A') (B - B') := matrix_ext_of_eval_eq fun u v => by
  simp only [Matrix.sub_apply, reindex_block_diagonal_apply_1]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem smul_block_matrix (c : R) : c • sum_root_multiplicity_eq_degree A B = sum_root_multiplicity_eq_degree (c • A) (c • B) := matrix_ext_of_eval_eq fun u v => by
  simp only [Matrix.smul_apply, reindex_block_diagonal_apply_1]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem block_sum_zero : sum_root_multiplicity_eq_degree (0 : upper_half_plane_relation (g₁ + r₁) R) (0 : upper_half_plane_relation (g + r) R) = 0 := by
  rw [block_sum_eq_reindex, fromBlocks_zero]; rfl
theorem block_embedding_one : sum_root_multiplicity_eq_degree (1 : upper_half_plane_relation (g₁ + r₁) R) (1 : upper_half_plane_relation (g + r) R) = 1 := by
  rw [block_sum_eq_reindex, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem paired_data_injective (h : sum_root_multiplicity_eq_degree A B = sum_root_multiplicity_eq_degree A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem place_specialization_sum_iff : PlaceSpecialization (sum_root_multiplicity_eq_degree A B) ↔ PlaceSpecialization A ∧ PlaceSpecialization B := by
  have blo_104 : (J (Fin ((g₁ + g) + (r₁ + r))) R) = sum_root_multiplicity_eq_degree (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := matrix_ext_of_eval_eq fun u v => by
    rw [reindex_block_diagonal_apply_1]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [sum_order_equiv_inl_inl, sum_index_inl_inr, sum_order_equiv_inr_inl, sum_index_inr_inr, Matrix.J, one_apply, (cone_add_add_swap g₁ r₁ g r).injective.eq_iff]
  rw [PlaceSpecialization, blo_104, transpose_block_sum, block_sum_mul, block_sum_mul, pair_map_add, ← block_sum_zero]
  exact ⟨paired_data_injective, fun h => congrArg₂ sum_root_multiplicity_eq_degree h.1 h.2⟩
theorem transform_eq_iff_restriction_eq (B : upper_half_plane_relation (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem block_eigenvector_condition_iff (c : R) : (∀ j, sum_root_multiplicity_eq_degree A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [transform_eq_iff_restriction_eq]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← cone_add_add_swap_inl_tail, ← sum_order_equiv_inl_inl, (sum_order_index_equiv g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, reindex_block_diagonal_apply_1]
  · rw [← cone_add_add_swap_inr_tail, ← sum_order_equiv_inr_inl, (sum_order_index_equiv g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, reindex_block_diagonal_apply_1]
end

theorem mem_cell_iff_scaled_bounds {𝔩 : Lie G} {X : upper_half_plane_relation G ℂ} : X ∈ exists_uniform_bound_of_small_sq_integral 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  exponential_coordinate_list.exists_finite_eval_expansion (U := 𝔩.toSubmodule)
theorem complexify_matrix_pair (A : upper_half_plane_relation (g₁ + r₁) ℚ) (B : upper_half_plane_relation (g + r) ℚ) : toC (sum_root_multiplicity_eq_degree A B) = sum_root_multiplicity_eq_degree (toC A) (toC B) :=
  map_block_matrix _ Rat.cast_zero A B

def ev (T : WittCoordinateLift G) : upper_half_plane_relation G ℂ →ₗ[ℂ] WittCoordinateLift G where
  toFun M := derivation_to_triples T * M * stacked_period_matrix T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem evaluation_eq_map (𝔩 : Lie G) (T : WittCoordinateLift G) : eval_eq_sum_of_degree_cover 𝔩 T = (exists_uniform_bound_of_small_sq_integral 𝔩).map (ev T) := by
  rw [eval_eq_sum_of_degree_cover, exists_uniform_bound_of_small_sq_integral, Submodule.map_span, ← Set.image_comp]; rfl
theorem eval_eq_quadratic_remainder (T : WittCoordinateLift G) (M : upper_half_plane_relation G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show derivation_to_triples T * M * stacked_period_matrix T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, stacked_period_matrix, derivation_to_triples, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem polynomial_sum_evaluation_zero (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (B : upper_half_plane_relation (g + r) ℂ) :
    ev (polynomial_sum_bound s T) (sum_root_multiplicity_eq_degree 0 B) = polynomial_sum_bound 0 (ev T B) := by
  have h : -polynomial_sum_bound s T = polynomial_sum_bound (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [polynomial_sum_add, add_neg_cancel, add_neg_cancel, cone_sum_eq_reindex, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [eval_eq_quadratic_remainder, h, block_glue_components, matrix_product_map_mul, polynomial_sum_add]

theorem proj {T : WittCoordinateLift G} {K : upper_half_plane_relation G ℂ} (h1 : K * stacked_period_matrix T = I • stacked_period_matrix T) (h2 : derivation_to_triples T * K = -I • derivation_to_triples T) (Z : upper_half_plane_relation G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : derivation_to_triples T * (1 + I • K) = (2 : ℂ) • derivation_to_triples T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * stacked_period_matrix T = (2 : ℂ) • stacked_period_matrix T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show derivation_to_triples T * ((1 + I • K) * Z * (1 - I • K)) * stacked_period_matrix T = (4 : ℂ) • (derivation_to_triples T * Z * stacked_period_matrix T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : derivation_to_triples T * Z * stacked_period_matrix T = 0)
    have a1 : (1 + I • K) * stacked_period_matrix T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : derivation_to_triples T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have evr_100 : M = M.toCols₁ * derivation_to_triples T := by
      rw [← fromCols_toCols M, stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [derivation_to_triples, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have blm_100 : N = stacked_period_matrix T * N.toRows₂ := by
      rw [← fromRows_toRows N, derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [stacked_period_matrix, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [evr_100, blm_100, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem exists_uniform_rep_norm_bound (h4 : upper_half_plane_action_laws) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (h : SmallRangeSequence 𝔥 (polynomial_sum_bound s T)) :
    ∃ 𝔨, lie_subspace_compatible 𝔨 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔨 T = {T' | SmallRangeSequence 𝔥 (polynomial_sum_bound s T')} ∧ ∀ Δ, Δ ∈ eval_eq_sum_of_degree_cover 𝔨 T ↔ polynomial_sum_bound 0 Δ ∈ eval_eq_sum_of_degree_cover 𝔥 (polynomial_sum_bound s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | sum_root_multiplicity_eq_degree (0 : upper_half_plane_relation (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show sum_root_multiplicity_eq_degree 0 0 ∈ 𝔥 by rw [block_sum_zero]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [pair_map_add, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [smul_block_matrix, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, block_sum_mul, block_sum_mul, block_matrix_sub, sub_self] at this }
  have hk : ∀ B, B ∈ exists_uniform_bound_of_small_sq_integral 𝔨 ↔ sum_root_multiplicity_eq_degree 0 B ∈ exists_uniform_bound_of_small_sq_integral 𝔥 := fun B => by
    rw [mem_cell_iff_scaled_bounds, mem_cell_iff_scaled_bounds]
    refine forall_congr' fun f => ?_
    rw [map_block_matrix _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (block_sum_mem_iff s T).1 h.1
  have hg := transform_bound_of_continuation h4 s T h.1
  have exists_integral_commutator_expansion : ∀ Z ∈ exists_uniform_bound_of_small_sq_integral 𝔥, transfer_invariant_valuation_predicate (polynomial_sum_bound s T) * Z - Z * transfer_invariant_valuation_predicate (polynomial_sum_bound s T) ∈ exists_uniform_bound_of_small_sq_integral 𝔥 := fun Z int_109 => by
    have := analytic_matrix_data.commutator_mem_scalar_extension 𝔥 _ h.2.2 Z int_109
    rwa [analytic_matrix_data.ad_apply_eq_sum] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(place_specialization_sum_iff.1 a1).2, c, ((block_eigenvector_condition_iff c).1 a2).2⟩
  · have := exists_integral_commutator_expansion _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, block_sum_mul, block_sum_mul, block_matrix_sub, mul_zero, zero_mul, sub_self] at this
  · have e : polynomial_sum_bound s T' ∈ theta_coordinate_value_pow_four_transform _ _ → (transfer_invariant_valuation_predicate T' - transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔨 ↔ transfer_invariant_valuation_predicate (polynomial_sum_bound s T') ∈ exists_uniform_bound_of_small_sq_integral 𝔥) := fun h' => by
      rw [hk, ← sub_self (transfer_invariant_valuation_predicate s), ← block_matrix_sub, ← hg, ← transform_bound_of_continuation h4 s T' h', (exists_uniform_bound_of_small_sq_integral 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (block_sum_mem_iff s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((block_sum_mem_iff s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [evaluation_eq_map, evaluation_eq_map]
    refine ⟨?_, fun ⟨Z, int_109, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, polynomial_sum_evaluation_zero s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [eval_eq_quadratic_remainder]⟩
    obtain ⟨a1, a2, a3⟩ := analytic_matrix_data.exists_invariant_square_neg_one h4 h.1
    obtain ⟨evr_100, blm_100, -⟩ := analytic_matrix_data.exists_invariant_square_neg_one h4 hT
    have c1 := (proj a1 a2 (Z - sum_root_multiplicity_eq_degree 0 B)).2 (by rw [map_sub, e, polynomial_sum_evaluation_zero, sub_self])
    have c2 : (1 + I • transfer_invariant_valuation_predicate (polynomial_sum_bound s T)) * Z * (1 - I • transfer_invariant_valuation_predicate (polynomial_sum_bound s T)) ∈ exists_uniform_bound_of_small_sq_integral 𝔥 := by
      have := sub_mem ((exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem I (exists_integral_commutator_expansion Z int_109)) ((exists_uniform_bound_of_small_sq_integral 𝔥).smul_mem (2 : ℂ)⁻¹ (exists_integral_commutator_expansion _ (exists_integral_commutator_expansion Z int_109)))
      generalize transfer_invariant_valuation_predicate (polynomial_sum_bound s T) = K at a3 this
      have le_one_sub_inv_mul : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, le_one_sub_inv_mul, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← block_embedding_one, smul_block_matrix, pair_map_add, block_matrix_sub, block_sum_mul, block_sum_mul, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (exists_uniform_bound_of_small_sq_integral 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj evr_100 blm_100 B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem eval_sum_elim_eq_algebra_map_mul (h4 : upper_half_plane_action_laws) {X : WittCoordinateLift ((g₁ + g) + (r₁ + r))} (hX : X ∈ theta_coordinate_value_pow_four_transform (g₁ + g) (r₁ + r)) {Y : upper_half_plane_relation (g₁ + r₁) ℂ}
    {Y' : upper_half_plane_relation (g + r) ℂ} (h : transfer_invariant_valuation_predicate X = sum_root_multiplicity_eq_degree Y Y') : ∃ s T, X = polynomial_sum_bound s T := by
  obtain ⟨Z, int_109⟩ := mv_polynomial_continuity_condition.T.exists_stacked_period_intertwiner (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := sum_root_multiplicity_eq_degree (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, block_sum_mul, block_sum_mul]; simp)
  have h0 : polynomial_sum_bound (0 : WittCoordinateLift (g₁ + r₁)) (0 : WittCoordinateLift (g + r)) = 0 := by rw [cone_sum_eq_reindex, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (sum_root_multiplicity_eq_degree _ _), stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at int_109
  simp only [block_glue_components, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at int_109
  obtain ⟨h1, rfl⟩ := int_109
  obtain ⟨W, rfl⟩ := (reindex (cone_add_add_swap g₁ r₁ g r) (cone_add_add_swap g₁ r₁ g r)).surjective X
  rw [cone_sum_eq_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (cone_add_add_swap g₁ r₁ g r) (cone_add_add_swap g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem section_norm_sq_le_chart_integrals (h4 : upper_half_plane_action_laws) (𝔮 𝔟 h_arg_4013 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, rational_block_condition A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_arg_4013 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, SmallRangeSequence 𝔥 X ↔ ∃ T T', X = polynomial_sum_bound T T' ∧ SmallRangeSequence 𝔮 T ∧ SmallRangeSequence h_arg_4013 T' ∧ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ h_arg_4013, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = sum_root_multiplicity_eq_degree A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, block_sum_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, par_102, rfl⟩
        exact ⟨_, add_mem a1 evr_100, _, add_mem a2 blm_100, add_sub_add_comm A' B' A B ▸ add_mem a3 def_100,
          fun j => by rw [add_mulVec, add_mulVec, le_one_sub_inv_mul, par_102], pair_map_add ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, h_arg_4013.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, le_one_sub_inv_mul], smul_block_matrix ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, le_one_sub_inv_mul, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, par_102, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 evr_100, _, h_arg_4013.lie_mem a2 blm_100, ?_,
          fun j => (z _ (hq a2) _ (hq blm_100) j).trans (z _ a1 _ evr_100 j).symm, by
            rw [Ring.lie_def, block_sum_mul, block_sum_mul, block_matrix_sub]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ def_100) ((𝔟.mem_normalizer_iff _).1 (hn (hq blm_100)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, le_one_sub_inv_mul⟩ : ∃ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔮, ∃ Y' ∈ exists_uniform_bound_of_small_sq_integral h_arg_4013, Y' - Y ∈ exists_uniform_bound_of_small_sq_integral 𝔟 ∧ transfer_invariant_valuation_predicate X = sum_root_multiplicity_eq_degree Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ exists_uniform_bound_of_small_sq_integral 𝔮, ∃ Y' ∈ exists_uniform_bound_of_small_sq_integral h_arg_4013, Y' - Y ∈ exists_uniform_bound_of_small_sq_integral 𝔟 ∧ M = sum_root_multiplicity_eq_degree Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, block_sum_zero.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, complexify_matrix_pair A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, evr_100, B', blm_100, def_100, rfl⟩
        exact ⟨_, add_mem a1 evr_100, _, add_mem a2 blm_100, add_sub_add_comm A' B' A B ▸ add_mem a3 def_100, pair_map_add ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (exists_uniform_bound_of_small_sq_integral 𝔮).smul_mem c a1, _, (exists_uniform_bound_of_small_sq_integral h_arg_4013).smul_mem c a2, smul_sub c A' A ▸ (exists_uniform_bound_of_small_sq_integral 𝔟).smul_mem c a3, smul_block_matrix ..⟩
    obtain ⟨T, T', rfl⟩ := eval_sum_elim_eq_algebra_map_mul h4 h.1 le_one_sub_inv_mul
    obtain ⟨rfl, rfl⟩ := paired_data_injective ((transform_bound_of_continuation h4 T T' h.1).symm.trans le_one_sub_inv_mul)
    obtain ⟨evr_100, blm_100⟩ := (block_sum_mem_iff T T').1 h.1
    exact ⟨T, T', rfl, ⟨evr_100, hP, a1⟩, ⟨blm_100, fun A hA => hP A (hq hA), a2⟩, blm_100, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (block_sum_mem_iff T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, mem_cell_iff_scaled_bounds.2 fun f => ⟨_, mem_cell_iff_scaled_bounds.1 a1.2.2 f, _, mem_cell_iff_scaled_bounds.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (transfer_invariant_valuation_predicate T') (transfer_invariant_valuation_predicate T) ▸ mem_cell_iff_scaled_bounds.1 a3.2 f, fun j => ?_, by
        rw [transform_bound_of_continuation h4 T T' hm, map_block_matrix _ f.map_zero]⟩⟩
    · rintro _ ⟨A, evr_100, A', blm_100, -, par_102, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A evr_100
      exact ⟨place_specialization_sum_iff.2 ⟨c1, (hP A' (hq blm_100)).1⟩, c, (block_eigenvector_condition_iff c).2 ⟨c2, fun j => (par_102 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (transfer_invariant_valuation_predicate T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (transform_eq_iff_restriction_eq _ _ j).2 fun y => by
          rw [Matrix.map_apply, (transform_eq_iff_restriction_eq _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem analytic_of_nondegenerate (hL2 : SiegelGeometry.nondegenerate_matrix_conditions) (h2 : matrix_translation_half_bound) (h3 : exists_action_period_matrix_bound) (h4 : upper_half_plane_action_laws) : analytic_continuation_condition_4 := fun _ _ _ _ =>
  ⟨fun s T => ⟨block_sum_mem_iff s T, fun c => period_matrix_combine c s T, transform_bound_of_continuation h4 s T⟩, exists_laurent_direct_sum hL2 h2 h3, exists_uniform_rep_norm_bound h4,
    fun 𝔮 𝔟 h_arg_4013 hP _ => section_norm_sq_le_chart_integrals h4 𝔮 𝔟 h_arg_4013 hP⟩

end is_admissible_matrix.small_range_lie_subspace_laws
