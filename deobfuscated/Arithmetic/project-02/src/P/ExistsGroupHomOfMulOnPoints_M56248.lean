import P.ExistsPartialSpecializationLift_M19882
import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds
open LocalFieldExtension_1 has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace IntegralClosureTower_1

theorem exists_group_hom_of_mul_on_points {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (exists_transformed_matrix_data : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := exists_rational_function_tower tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toSplitLieQuotient x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [algebra_map_adjoin_eval, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 exists_transformed_matrix_data)
  have hj : ∀ p, j (toSplitLieQuotient x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toSplitLieQuotient x)) = 0 := by rw [aeval_map_eq_aeval_aeval, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toSplitLieQuotient x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← exists_generators_in_adjoin top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', aeval_aeval_eq_eval_map, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (exists_generators_in_adjoin top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← algebra_map_adjoin_eval, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end IntegralClosureTower_1
open IntegralClosureTower_1

theorem integer_polynomial_pair_of_specialization (h : ValuationSpecialization) : integer_polynomial_pair_condition := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' lie_bracket_intertwining tr m top hG exists_transformed_matrix_data top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ lie_bracket_intertwining
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := lie_bracket_intertwining a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have relation_term_self_adjoint_projection : y ∈ V.V := root_eq_zero_or_mem V.V m'.ne_zero (fun i => by
    simpa using (residue_eval_relation V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((aeval_aeval_eq_eval_map x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, specialize_coefficients⟩ : ∃ φ : M →+* V.extended_coordinate_values, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.dist_le_of_rare_residue_error x ∧
      φ y' = V.dist_le_of_rare_residue_error y := by
    let _ := ((algebraMap (ResidueField W) V.extended_coordinate_values).comp e.symm.toRingHom).toAlgebra
    refine exists_group_hom_of_mul_on_points exists_transformed_matrix_data (transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => transcendental_iff_not_mem_range.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (residue_eval_relation V hV.1 relation_term_self_adjoint_projection G).2
    rw [hG, V.ad_mul_vec_eq_zero_map, aeval_aeval_map] at this
    rw [aeval_aeval_map, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.extended_coordinate_values) (e.symm_apply_eq.2 (he a).symm)
  let μ : DifferentialLieComparison k M (ResidueField W) V.extended_coordinate_values := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error x⟯ V.extended_coordinate_values = G.natDegree * μ.finrank_adjoin_le_card_of_galois_labels := by
    have := finrank_map_eq_mul μ k⟮x'⟯.toSubfield
    rw [← adjoin_simple_map_subfield] at this
    rw [hd, ← ex]
    exact this
  have le := finrank_span_le_of_generic_relations top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := finite_dimensional_adjoin_transcendental exists_transformed_matrix_data
    rw [hd]; exact finrank_pos
  have d1 : μ.finrank_adjoin_le_card_of_galois_labels = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.flag_rank_pos
  rw [d1, mul_one] at sum
  have one : exists_bounded_irreducible_cover W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := finite_dimensional_adjoin_transcendental ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.dist_le_of_rare_residue_error x⟯ V'.extended_coordinate_values = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.degree_eq_one_iff_surjective.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, relation_term_self_adjoint_projection, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 specialize_coefficients.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.transcendental_place_condition K L W hW x tr c ∅ (by simp)
  rw [(DifferentialLieComparison.symplectic_similitude_product_transport d1).2.2.1]
  simpa [one, hD, hE, ValuationExtensionWithFrame.g] using this

end w_arith.UniformTestBounds
