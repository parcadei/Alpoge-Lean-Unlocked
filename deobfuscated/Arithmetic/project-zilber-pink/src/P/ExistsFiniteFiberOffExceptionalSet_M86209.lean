import P.TendstoOfFlatValuationTransfer_M92134
import P.DifferentialValuationCut_M32708
import P.GeneratedLeOfSubset_M15673
import P.ExistsBoundedDegreeMap_M93542

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix Complex finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison is_admissible_matrix.LT.ComplexMatrices PeriodDomainRepresentation
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift)
open is_admissible_matrix (polynomial_sum_bound theta_coordinate_value_pow_four_transform bounded_doubled_coordinates extend_matrix_subspace idempotent_glue_mul)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r}

def mem_subfield_of_algebraic_sequence (𝔲 : is_admissible_matrix.Sub r) : is_admissible_matrix.Sub (r + r) := (𝔲.prod 𝔲).map (bilinear_operation_bound ℚ finSumFinEquiv).toLinearMap
theorem symmetric_of_mem_span (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ mem_subfield_of_algebraic_sequence 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (auxiliary_polynomial_substitution_1 _ u) transpose_zero (auxiliary_polynomial_substitution_1 _ v)).submatrix _
theorem block_subspace_decomposition_exists {S : WittCoordinateLift (r + r)} : S ∈ extend_matrix_subspace ℂ (mem_subfield_of_algebraic_sequence 𝔲) ↔ ∃ P ∈ extend_matrix_subspace ℂ 𝔲, ∃ Q ∈ extend_matrix_subspace ℂ 𝔲, S = bilinear_operation_bound ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((extend_matrix_subspace ℂ 𝔲).prod (extend_matrix_subspace ℂ 𝔲)).map (bilinear_operation_bound ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (bilinear_map_base_change S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact is_admissible_matrix.exponential_coordinate_list.exists_finite_eval_expansion.2 fun f => ⟨(_, _), ⟨is_admissible_matrix.exponential_coordinate_list.exists_finite_eval_expansion.1 u f, is_admissible_matrix.exponential_coordinate_list.exists_finite_eval_expansion.1 v f⟩, (bilinear_map_base_change (P, Q) _ f.map_zero).symm⟩⟩
theorem embedding_preserves_block_sum (P Q : WittCoordinateLift r) : idempotent_glue_mul (g + g) (bilinear_operation_bound ℂ finSumFinEquiv (P, Q)) = polynomial_sum_bound (idempotent_glue_mul g P) (idempotent_glue_mul g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (is_admissible_matrix.cone_add_add_swap g r g r).surjective a
  obtain ⟨b, rfl⟩ := (is_admissible_matrix.cone_add_add_swap g r g r).surjective b
  rw [polynomial_sum_bound, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cone_swap_left_cast, cone_add_add_swap_inl_tail, cone_swap_right_cast, cone_add_add_swap_inr_tail, idempotent_glue_mul, block_sum_eq_reindex_1, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : is_admissible_matrix.ComplexMatrixIdentities) (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) {T T' : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r)
include l auxiliary_polynomial_substitution_1 h
theorem mem_auxiliary_iff_exists_sum (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) {Y} : Y ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲)) (polynomial_sum_bound T T') ↔
    ∃ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, ∃ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T', Y = polynomial_sum_bound Z Z' := by
  rw [is_admissible_matrix.C.mem_product_bottom_iff l (symmetric_of_mem_span auxiliary_polynomial_substitution_1) ((block_sum_mem_iff _ _).2 ⟨h, h'⟩), is_admissible_matrix.C.mem_product_bottom_iff l auxiliary_polynomial_substitution_1 h, is_admissible_matrix.C.mem_product_bottom_iff l auxiliary_polynomial_substitution_1 h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := block_subspace_decomposition_exists.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [embedding_preserves_block_sum, polynomial_sum_add]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, block_subspace_decomposition_exists.2 ⟨P, u, Q, v, rfl⟩, by rw [embedding_preserves_block_sum, polynomial_sum_add]⟩
theorem doubled_coordinates_le {𝔨 : SiegelGeometry.Lie (g + r)} (s : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T) : bounded_doubled_coordinates g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((is_admissible_matrix.C.mem_product_bottom_iff l auxiliary_polynomial_substitution_1 h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.continuous_group_condition g r).1 T h
  obtain ⟨-, c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := (l.continuous_group_condition g r).2.1 (is_admissible_matrix.local_component_lifting T) h.2 (is_admissible_matrix.elliptic_quotient_parameter T) _ (b.add ((auxiliary_polynomial_substitution_1 S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 curve_point_vanishing_of_fiber_hypotheses
  have e : is_admissible_matrix.transfer_invariant_valuation_predicate (T + idempotent_glue_mul g (S.map Rat.cast)) = is_admissible_matrix.transfer_invariant_valuation_predicate T + (2 * I) • is_admissible_matrix.toC (is_admissible_matrix.bounded_aeval_of_common_denominator 0 0 0 S) := by
    rw [(l.analytic_matrix_condition_20 g r _ m).2.2.1, (l.analytic_matrix_condition_20 g r _ h).2.2.1, c1, c2, curve_point_vanishing_of_fiber_hypotheses, show is_admissible_matrix.toC _ = _ from is_admissible_matrix.analytic_matrix_data.map_block_construction_1 (Rat.castHom ℂ) _ _ _ _,
      ((l.scalar_field_condition g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev sec_103 (p z : B.P r) : B₂.P (r + r) := (polynomial_sum_bound p.1 z.1, thi_100 e p.2 z.2)
variable {e} (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (valuation_bound_polynomial_eval : analytic_polynomial_principle e) {p z : B.P r} {l : B₂.L (r + r)}
include valuation_bound_polynomial_eval
theorem automorphy_factor_mem_1 : sec_103 e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (block_sum_mem_iff _ _) (valuation_bound_polynomial_eval.2.1 _ _)).trans and_and_and_comm
theorem endpoints_mem_of_small_range (h : SmallRangeSequence l (sec_103 e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (automorphy_factor_mem_1 valuation_bound_polynomial_eval).1 ⟨h.1.1, (image_mem_iff_of_transform B₂ h.1.1).1 h.2.1⟩
include a
theorem neg_eq_of_pairing_le_neg_two {E₂ : IsHypersurfacePresentation} {e₂} (p₂ : analytic_polynomial_principle (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, SmallRangeSequence l (sec_103 e p z) ↔ LieFactorIsomorphism B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := coordinate_neighborhood.exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨b₂, -, m₂⟩ := coordinate_neighborhood.exists_differential_span_certificate_1 B₂.real_bound_of_theta_relations
  obtain ⟨Λ, h⟩ := exists_separating_coordinates valuation_bound_polynomial_eval p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, dot_product_singleton_words⟩ := (block_sum_mem_iff _ _).1 u.1
  refine and_congr ((image_mem_iff_of_transform B₂ u.1).trans ((valuation_bound_polynomial_eval.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (image_mem_iff_of_transform B m1) (image_mem_iff_of_transform B dot_product_singleton_words))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.exists_integral_commutator_expansion]; exact s _ c _ d)) ?_)
  rw [h.image_kernel_factorizations a.l m1 dot_product_singleton_words, ← real_of_rat_int_matrix]
  exact mem_residue_set_comap.symm
theorem section_congruence_invariant (lv : F.CanonicalHeights_1) (m : p ∈ B.X r) {γ} (u : is_admissible_matrix.laurent_series_compatible γ) {δ} (v : δ ∈ B.D.norm_kronecker_eq_mul 3) :
    ∃ γ', is_admissible_matrix.laurent_series_compatible γ' ∧ ∃ δ' ∈ B₂.D.norm_kronecker_eq_mul 3, ∀ w ∈ B.X r, sec_103 e p (aeval_preserves_congruence γ δ w) = aeval_preserves_congruence γ' δ' (sec_103 e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.analytic_continuity_1 g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (mem_block_group_iff valuation_bound_polynomial_eval lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (polynomial_sum_bound · _) (is_admissible_matrix.one_matrix_action _))).symm
  · exact ((arithmetic_action_block_sum 1 δ p.2 w.2).trans (congrArg (bound_succ_of_transfer e · (arithmeticAction_1 δ w.2)) (local_approximation_bound.one_matrix_action p.2))).symm
variable (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm)
include y auxiliary_polynomial_substitution_1
omit valuation_bound_polynomial_eval y in
theorem block_sum_has_small_range {𝔥} (u : bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲) ≤ 𝔥) (T T' : WittCoordinateLift (g + r)) (h : is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound T T')) :
    ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T', is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound Z Z') := fun Z c Z' d => h.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono u _
  ((mem_auxiliary_iff_exists_sum a.l auxiliary_polynomial_substitution_1 ((block_sum_mem_iff _ _).1 h.1).1 ((block_sum_mem_iff _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem exi_113 (h : SmallRangeSequence l (sec_103 e p z)) (u : bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲) ≤ l.1) : ∃ k, lie_subspace_compatible k z ∧ bounded_doubled_coordinates g 𝔲 ≤ k.1 ∧ analytic_sequence_of_auxiliary_hypotheses k z = {w | SmallRangeSequence l (sec_103 e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := neg_eq_of_pairing_le_neg_two a valuation_bound_polynomial_eval p₂ h.2.2.1
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := (a.l.analytic_continuity_1 g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := ((q p z).1 h).2
  obtain ⟨m1, dot_product_singleton_words⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ derivation_residue_set (G.comap (append_linear_map ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ bound_succ_of_transfer e₂ 0 w ∈ derivation_residue_set G := fun w =>
    mem_real_span_of_rational_duals.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ bound_succ_of_transfer e₂ 0 w = bound_succ_of_transfer e₂ 0 (φ ∘ w) from (map_transfer_eq_transfer_map 0 w φ).trans (congrArg (bound_succ_of_transfer e₂ · _) (funext fun _ => φ.map_zero))]; rfl) mem_real_span_of_rational_duals.symm)
  refine ⟨(𝔨, G.comap (append_linear_map ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨shifted_commutator_sandwich_eq_zero, dot_product_singleton_words, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    doubled_coordinates_le a.l auxiliary_polynomial_substitution_1 shifted_commutator_sandwich_eq_zero.1 fun T t => mul_106.ge (block_sum_has_small_range a auxiliary_polynomial_substitution_1 u _ _ h.1 _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ (endpoints_mem_of_small_range valuation_bound_polynomial_eval h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (mul_106 ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (bound_succ_of_transfer e₂ 0 v) i (bound_succ_of_transfer e₂ 0 w) j
    rwa [ad_pair_apply p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (bound_succ_of_transfer e₂ _ _) *ᵥ bound_succ_of_transfer e₂ 0 _ ∈ derivation_residue_set G := lie_sub_of_sub t2 (bound_succ_of_transfer e₂ _ _) matrix_submodule_bound_combined _ ((c _).1 (rational_cast_mem_real_span j))
    rwa [ad_pair_apply p₂, mulVec_zero] at this
  · rw [show bound_succ_of_transfer e₂ 0 (B.image_kernel_factorizations w - B.image_kernel_factorizations z) = bound_succ_of_transfer e₂ (B.image_kernel_factorizations p) (B.image_kernel_factorizations w) - bound_succ_of_transfer e₂ (B.image_kernel_factorizations p) (B.image_kernel_factorizations z) by rw [transfer_sub, sub_self]]
    exact (derivation_residue_set G).sub_mem_iff_left matrix_submodule_bound_combined
theorem small_range_section_relation (exists_ring_maps_with_nilpotent_images : filtration_integrability_condition_1) {S} : DifferentialValuationCut M 𝔲 p S ↔ ∃ l z, SmallRangeSequence l (sec_103 e p z) ∧ bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲) ≤ l.1 ∧ S = mem_of_iterate_smul_relation M {w | SmallRangeSequence l (sec_103 e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, exists_ring_maps_with_nilpotent_images⟩ := exists_ring_maps_with_nilpotent_images g r B B B₂ e E₂ e₂ valuation_bound_polynomial_eval p₂
    obtain ⟨U, -, exists_ring_maps_with_nilpotent_images⟩ := exists_ring_maps_with_nilpotent_images G
    refine ⟨(𝔥, U), z, (exists_ring_maps_with_nilpotent_images _ _ _).2 t, doubled_coordinates_le a.l (symmetric_of_mem_span auxiliary_polynomial_substitution_1) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (exists_ring_maps_with_nilpotent_images _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (mem_auxiliary_iff_exists_sum a.l auxiliary_polynomial_substitution_1 ((block_sum_mem_iff _ _).1 t.1.1).1 ((block_sum_mem_iff _ _).1 t.1.1).2).1 c
    exact t.1.mem_auxiliary_sequence_of_small_range.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := neg_eq_of_pairing_le_neg_two a valuation_bound_polynomial_eval p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, mem_orbit_closure_of_mem h⟩, block_sum_has_small_range a auxiliary_polynomial_substitution_1 u, congrArg _ (Set.ext (q p))⟩
end ArithmeticMatrix.T
