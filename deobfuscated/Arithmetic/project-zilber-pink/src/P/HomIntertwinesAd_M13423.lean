import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module

theorem mem_homogeneous_system_of_extension {n : ℕ} {L L' : IntegralLieBracket n} {g g' : transform_compatible n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : complex_coordinate_condition n ℝ} (a : g *ᵥ x ∈ homogeneous_system_of_integral_extension L') : x ∈ homogeneous_system_of_integral_extension L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * scaled_mul_mem_filtration L' ℝ * g = scaled_mul_mem_filtration L ℝ := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem hom_intertwines_ad (h : D.Hom D' α) (x : complex_coordinate_condition D.n ℝ) : exists_positive_trace_ratio α * ad D.L ℝ x = ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ x) * exists_positive_trace_ratio α := by
  induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, h.1, matrix_transform_mul_1]
  | zero => simp [ad_zero_2]
  | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]
theorem bijective_mul_vec_and_image_cover (h : D.OrderedFamilyIso D' α) : Function.Bijective (exists_positive_trace_ratio α).mulVec ∧ D'.X ⊆ (exists_positive_trace_ratio α).mulVec '' D.X := by
  have k := hom_intertwines_ad h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : exists_positive_trace_ratio α = u.1 := hu.symm
  replace h2 : exists_positive_trace_ratio α *ᵥ y ∈ prime_quotient_substitution_relations L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => mem_homogeneous_system_of_extension u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem group_module_condition_2 : F.continuous_polynomial_condition_36 := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, lie_bracket_intertwining⟩, on⟩ := bijective_mul_vec_and_image_cover h
  have k : ∀ x z, exists_positive_trace_ratio α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ x) *ᵥ exists_positive_trace_ratio α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, hom_intertwines_ad h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, exists_positive_trace_ratio α *ᵥ x ∈ derivation_residue_set (Submodule.map α.mulVecLin U) ↔ x ∈ derivation_residue_set U := fun U x => by
    rw [map_mem_of_generators_mem]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : derivation_residue_set (U.map α.mulVecLin) ⊓ D'.pp (exists_positive_trace_ratio α *ᵥ y) = (derivation_residue_set U ⊓ D.pp y).map (exists_positive_trace_ratio α).mulVecLin := by
    rw [Submodule.map_inf _ inj, map_mem_of_generators_mem]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := lie_bracket_intertwining z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.lie_subspace_compatible (U.map α.mulVecLin) (exists_positive_trace_ratio α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← lifted_matrix_mul_vec, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, p, ← (Submodule.equivMapOfInjective (exists_positive_trace_ratio α).mulVecLin inj _).finrank_eq, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound],
    le_antisymm (sInf_le ⟨s1 _ (small_range_sequence_of_det hU.1).2.1, (m _ _).2 (small_range_sequence_of_det hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (small_range_sequence_of_det N.1).2.1, mem_residue_set_comap.2 (small_range_sequence_of_det N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => mem_residue_set_comap.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (exists_positive_trace_ratio α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (exists_positive_trace_ratio α) x y).symm ▸ a.2)⟩, rfl⟩

end finite_scale_index.L
