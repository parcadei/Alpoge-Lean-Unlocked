import P.EmbeddingWeightHypotheses_M35156
import P.ArithmeticAction_M57438
import P.ExistsUniformTraceBound_M21989
import P.ProjectionEqOfBracketEqZero_M34072

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.fib_100.coordinate_neighborhood
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal PlaceSpecialization GermExpressionBound exi_130)

section
variable {E F : IsHypersurfacePresentation} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : RootCorootAxioms E.n} {y : complex_coordinate_condition E.n ℝ} {z : complex_coordinate_condition F.n ℝ}
structure NaturalMatrixEmbedding (E F : IsHypersurfacePresentation) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (exists_positive_trace_ratio α).mulVecLin
  exists_integral_commutator_expansion : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : NaturalMatrixEmbedding E F α)
include h
theorem NaturalMatrixEmbedding.pow_mul_mem_of_span_mul_le : exists_positive_trace_ratio α *ᵥ y ∈ derivation_residue_set (U.map α.mulVecLin) ↔ y ∈ derivation_residue_set U := by
  rw [map_mem_of_generators_mem]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem NaturalMatrixEmbedding.fg_adjoin_and_is_transcendence_basis : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← mem_residue_set_iff, ← h.pow_mul_mem_of_span_mul_le, lifted_matrix_mul_vec, mem_residue_set_iff, h.exists_integral_commutator_expansion]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.exists_integral_commutator_expansion a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (exists_positive_trace_ratio α *ᵥ w) = exists_positive_trace_ratio α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem NaturalMatrixEmbedding.exists_spanning_field_generators (o : E.lie_subspace_compatible U y) : F.lie_subspace_compatible (U.map α.mulVecLin) z := ⟨hz, h.fg_adjoin_and_is_transcendence_basis.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← lifted_matrix_mul_vec, r]
  exact h.pow_mul_mem_of_span_mul_le.2 (o.2.2 a u)⟩
theorem NaturalMatrixEmbedding.dyadic_quadratic_valuation_bound : F.dyadic_quadratic_valuation_bound (U.map α.mulVecLin) z = E.dyadic_quadratic_valuation_bound U y := by
  have : derivation_residue_set (U.map α.mulVecLin) ⊓ F.pp z = (derivation_residue_set U ⊓ E.pp y).map (exists_positive_trace_ratio α).mulVecLin := by
    rw [map_mem_of_generators_mem]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := ad_sq_eq_neg hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def zero_free_polydisc_iff_ring_bifiltration : (upper_half_plane_relation g R × upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (g + g) R := (reindexAlgEquiv R R (is_admissible_matrix.spe_100 g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem block_diagonal_compatibility (p : upper_half_plane_relation g R × upper_half_plane_relation g R) : zero_free_polydisc_iff_ring_bifiltration g R p = reindex (is_admissible_matrix.spe_100 g g) (is_admissible_matrix.spe_100 g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem block_matrix_ext {A : upper_half_plane_relation (g + g) R} {p : upper_half_plane_relation g R × upper_half_plane_relation g R}
    (h : ∀ u v, A (is_admissible_matrix.spe_100 g g u) (is_admissible_matrix.spe_100 g g v) = fromBlocks p.1 0 0 p.2 u v) : A = zero_free_polydisc_iff_ring_bifiltration g R p :=
  Matrix.ext fun a b => by rw [block_diagonal_compatibility, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem translated_action_injective : Function.Injective (zero_free_polydisc_iff_ring_bifiltration g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem zero_free_polydisc_of_coeff_dependent {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : upper_half_plane_relation g R) :
    (zero_free_polydisc_iff_ring_bifiltration g R (A, B)).map f = zero_free_polydisc_iff_ring_bifiltration g S (A.map f, B.map f) := by
  simp only [block_diagonal_compatibility, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem transpose_doubled_embedding (A B : upper_half_plane_relation g R) : (zero_free_polydisc_iff_ring_bifiltration g R (A, B))ᵀ = zero_free_polydisc_iff_ring_bifiltration g R (Aᵀ, Bᵀ) := by
  simp only [block_diagonal_compatibility, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem symplectic_matrix_eq_doubled_embedding : J (Fin (g + g)) R = zero_free_polydisc_iff_ring_bifiltration g R (J (Fin g) R, J (Fin g) R) := block_matrix_ext fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [is_admissible_matrix.spe_100, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem doubled_embedding_preserves_specialization {A B : upper_half_plane_relation g R} (a : PlaceSpecialization A) (b : PlaceSpecialization B) : PlaceSpecialization (zero_free_polydisc_iff_ring_bifiltration g R (A, B)) := by
  rw [PlaceSpecialization, symplectic_matrix_eq_doubled_embedding, transpose_doubled_embedding, ← map_mul, ← map_mul, ← map_add, ← map_zero (zero_free_polydisc_iff_ring_bifiltration g R)]
  exact congrArg _ (Prod.ext a b)
theorem common_multiple_add {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → upper_half_plane_relation g ℤ) (c' : Fin n' → upper_half_plane_relation g ℤ) (x : complex_coordinate_condition n R) (x' : complex_coordinate_condition n' R) :
    commute_or_bounded_common_multiple R (bound_succ_of_transfer e c c') (bound_succ_of_transfer e x x') = commute_or_bounded_common_multiple R c x + commute_or_bounded_common_multiple R c' x' := by
  simp only [fixed_pair_count, ← e.sum_comp, transfer_eval_product_index, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem transformed_pair_relation {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') (x : complex_coordinate_condition n ℚ) (x' : complex_coordinate_condition n' ℚ) :
    inv_height_bound_iff_mul_mem (exi_114 e γ δ) *ᵥ bound_succ_of_transfer e x x' = bound_succ_of_transfer e (inv_height_bound_iff_mul_mem γ *ᵥ x) (inv_height_bound_iff_mul_mem δ *ᵥ x') := by rw [inv_height_bound_iff_mul_mem, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl

variable {B B' : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {E₂ : IsHypersurfacePresentation} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ) (b' : Fin B'.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ) (b₂ : Fin B₂.LieDirectSumDecomposition.n → upper_half_plane_relation (g + g) ℤ)
structure SeparatingLevelCoordinates (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : analytic_polynomial_principle e) (p₂ : analytic_polynomial_principle e₂) (m : PadicComplexRealization B.LieDirectSumDecomposition b B.π) (m' : PadicComplexRealization B'.LieDirectSumDecomposition b' B'.π) (m₂ : PadicComplexRealization B₂.LieDirectSumDecomposition b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ bound_succ_of_transfer e₂ (bound_succ_of_transfer B.e a d) (bound_succ_of_transfer B'.e a' d') =
    bound_succ_of_transfer B₂.e s (bound_succ_of_transfer e d d') ∧ commute_or_bounded_common_multiple R b₂ s = zero_free_polydisc_iff_ring_bifiltration g R (commute_or_bounded_common_multiple R b a, commute_or_bounded_common_multiple R b' a')
variable {e e₂ b b' b₂}
theorem exists_separating_coordinates (p : analytic_polynomial_principle e) (p₂ : analytic_polynomial_principle e₂) (m : PadicComplexRealization B.LieDirectSumDecomposition b B.π) (m' : PadicComplexRealization B'.LieDirectSumDecomposition b' B'.π) (m₂ : PadicComplexRealization B₂.LieDirectSumDecomposition b₂ B₂.π) :
    ∃ Λ, SeparatingLevelCoordinates e e₂ b b' b₂ Λ := by
  have z : ∀ n, PlaceSpecialization (0 : upper_half_plane_relation n ℤ) := fun n => (matrix_subspace_2 n ℤ).zero_mem
  choose u hu using fun i => m₂.lie_bracket_intertwining (bound_succ_of_transfer e₂ (bound_succ_of_transfer B.e (fun i => zero_free_polydisc_iff_ring_bifiltration g ℤ (b i, 0)) 0) (bound_succ_of_transfer B'.e (fun i => zero_free_polydisc_iff_ring_bifiltration g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [transfer_eval_product_index, Sum.elim_inl, transfer_eval_product_index]
      exacts [doubled_embedding_preserves_specialization (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [transfer_eval_product_index, Sum.elim_inr, transfer_eval_product_index]
      exacts [doubled_embedding_preserves_specialization (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (bound_succ_of_transfer B₂.e (fun i k => u k i) (bound_succ_of_transfer e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : bound_succ_of_transfer e₂ (bound_succ_of_transfer B.e a d) (bound_succ_of_transfer B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (map_transfer_eq_transfer_map _ _ fun v : complex_coordinate_condition E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((pair_eq_pair_iff_1 _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (map_transfer_eq_transfer_map _ _ fun v : complex_coordinate_condition E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((pair_eq_pair_iff_1 _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, transfer_eval_product_index]
  · simp [dotProduct, Pi.single_apply, ← hw, transfer_eval_product_index]
  · simp only [map_sum, map_smul, ← map_common_multiple, hu]
    refine (fixed_pair_count w).symm.trans ?_
    rw [← hw, common_multiple_add, common_multiple_add, common_multiple_add]
    simp only [fixed_pair_count, zero_free_polydisc_of_coeff_dependent (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem exists_theta_mem_mul_with_smul_identity {R : Type} (w : complex_coordinate_condition E₂.n R) : ∃ a d a' d', w = bound_succ_of_transfer e₂ (bound_succ_of_transfer B.e a d) (bound_succ_of_transfer B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := exists_split_fin_vector e₂ w
  obtain ⟨a, d, rfl⟩ := exists_split_fin_vector B.e u
  obtain ⟨a', d', rfl⟩ := exists_split_fin_vector B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem real_of_rat_int_matrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : exists_positive_trace_ratio (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : SeparatingLevelCoordinates e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem SeparatingLevelCoordinates.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ bound_succ_of_transfer e₂ (bound_succ_of_transfer B.e a d) (bound_succ_of_transfer B'.e a' d') = bound_succ_of_transfer B₂.e s t ↔
    commute_or_bounded_common_multiple R b₂ s = zero_free_polydisc_iff_ring_bifiltration g R (commute_or_bounded_common_multiple R b a, commute_or_bounded_common_multiple R b' a') ∧ t = bound_succ_of_transfer e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, pair_eq_pair_iff_1, h.m₂.common_multiple_map_injective.eq_iff, eq_comm, eq_comm (a := t)]
theorem SeparatingLevelCoordinates.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans coordinate_pair_zero.symm)
  have u := translated_action_injective ((map_zero (zero_free_polydisc_iff_ring_bifiltration g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 (coordinate_pair_zero.trans v)
  rw [← h.m.common_multiple_map_injective ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.common_multiple_map_injective ((map_zero _).trans (congrArg Prod.snd u)), coordinate_pair_zero, coordinate_pair_zero,
    coordinate_pair_zero]
theorem SeparatingLevelCoordinates.exists_integral_commutator_expansion (v w : complex_coordinate_condition E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', ad_pair_apply h.p₂, ad_pair_apply B.prod_map_permuted_ratio, ad_pair_apply B'.prod_map_permuted_ratio, ad_pair_apply B₂.prod_map_permuted_ratio, h.iff, h.m₂.exists_integral_commutator_expansion, h.m.exists_integral_commutator_expansion, h.m'.exists_integral_commutator_expansion, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, ad_pair_apply h.p ..⟩
end
theorem SeparatingLevelCoordinates.antilinear_part_eq : NaturalMatrixEmbedding E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [real_of_rat_int_matrix]; exact h.inj, h.exists_integral_commutator_expansion⟩
theorem SeparatingLevelCoordinates.algebraic_adjoin_of_dimension_gap (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (lv : F.CanonicalHeights_1) {γ} (m : γ ∈ E₂.norm_kronecker_eq_mul 3) : ∃ η, finite_scale_index.real_matrix_condition B₂.E.L B₂.E.y₀ η ∧
    ∀ w, inv_height_bound_iff_mul_mem η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (inv_height_bound_iff_mul_mem γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (mem_block_group_iff h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (mem_block_group_iff B.prod_map_permuted_ratio lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (mem_block_group_iff B'.prod_map_permuted_ratio lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.quadratic_form_le_of_weight_bound exists_square_decomposition_of_quartic l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.quadratic_form_le_of_weight_bound exists_square_decomposition_of_quartic l1 (((lv _ 3).1 _).1 v').1
  let β₂ : GermExpressionBound (g + g) := ⟨zero_free_polydisc_iff_ring_bifiltration g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, symplectic_matrix_eq_doubled_embedding, transpose_doubled_embedding, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.exists_derivative_preimage_of_closed exists_square_decomposition_of_quartic β₂
  refine ⟨exi_114 B₂.e α₂ (exi_114 e δ δ'), (real_block_matrix_condition_iff B₂.prod_map_permuted_ratio _ _).2 ⟨s, (real_block_matrix_condition_iff h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, SiegelGeometry.scaled_corrections_mem_valuation_subring.val_mul_inv_val]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, transformed_pair_relation]
  refine (h.iff.2 ⟨analytic_growth_of_local_bounds i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from zero_free_polydisc_of_coeff_dependent _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end ArithmeticMatrix.T
