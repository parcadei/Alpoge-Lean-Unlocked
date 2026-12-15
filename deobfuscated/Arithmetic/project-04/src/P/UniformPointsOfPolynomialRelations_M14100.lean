import P.RankedValueSpace_M16746
import P.ExistsUniversalSupportPolynomial_M69354
import P.AlgebraicRelationOfCofiniteSpecializat_M69660
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralPolynomialExtension.Y
open MvPolynomial IntermediateField Set GT
open DynamicalSetting_1 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open IntegralPolynomialRelations_3 (ZeroFreePolydisc RelativelyClosedPullbackField ideal_degree_condition U le_upper_bound)
open UniformPoints_1.Y (projection_inverse_identities)
open Fintype (card)
theorem uniform_points_of_polynomial_relations (uniform_polynomial_relations : UniformPoints_1.Y.general_type_subfield_existence_condition) (uniform_points_of_parabolic_condition : UniformPoints_1.Y.bounded_ratio_generators_of_general_type) (lw : UniformPoints_1.Y.RankedValueSpace) (sub : UniformBounds_1.parabolic_automorphism_condition) (down : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (exi_138 : IntegralPolynomialRelations_3.eventual_linear_change_height_criterion)
    (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) : UniformPoints_1.Y.number_field_subextension_hypothesis := by
  intro exists_monic_division_degree_bound wp
  obtain ⟨C₁, b₁, h₁⟩ := uniform_polynomial_relations exists_monic_division_degree_bound wp
  obtain ⟨C₂, b₂, h₂⟩ := uniform_points_of_parabolic_condition exists_monic_division_degree_bound
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, h_arg_13656, hg⟩ := exists_uniform_lattice_bound_1 UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le b₁ b₂ b₃
  refine ⟨fun s => U 71 (h_arg_13656 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT cont_diff_at_smul_fderiv_apply dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, eventually_zero_of_wronskian_eq_zero, gt⟩ := h₁ s K ι N T η cd hT cont_diff_at_smul_fderiv_apply dom
  obtain ⟨e0, e2, finite_prime_condition_of_max_valuation_diff, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 finite_prime_condition_of_max_valuation_diff
  generalize h_arg_13656 s = g₄ at finite_prime_condition_of_max_valuation_diff
  have l1 := le_upper_bound 25 g₀
  have exists_square_decomposition_of_quartic := le_upper_bound 1 (C₂ (U 25 g₀) + U 25 g₀)
  have exi_119 := le_upper_bound 35 g₂
  have exists_affine_fourth_power_repr := le_upper_bound 71 g₄
  have h_le_1771 : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have period_growth := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, even_height_reindex⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) base_field),
    I = Ideal.span (rename Sum.inl '' {A ∈ eval_eq_zero_of_mapped_theta_vanishing base_field η | ZeroFreePolydisc s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : ideal_degree_condition g₀ I := IntegralPolynomialRelations_3.ideal_degree_condition.reindex_bounded_family even_height_reindex (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).exists_polynomial_lift_with_support (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).exists_polynomial_lift_with_support (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra base_field M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) base_field),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have shifted_commutator_sandwich_eq_zero : ∀ (M : Type) [Field M] [Algebra base_field M] (κ : ι → M) (x : Fin n × Fin N → M), eval_eq_zero_of_mapped_theta_vanishing base_field η ≤ eval_eq_zero_of_mapped_theta_vanishing base_field κ → (∀ i, (fun l => x (i, l)) ∈ projection_inverse_identities T κ) →
      I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim κ x) := fun M _ _ κ x u v => even_height_reindex.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := annihilator_extension exi_138 (shifted_commutator_sandwich_eq_zero K η ξ le_rfl m) (fun A a => cont_diff_at_smul_fderiv_apply.2.le (J := I.comap (rename Sum.inl : _ →ₐ[base_field] _)) (fun A a p => even_height_reindex.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (even_height_reindex.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, polynomial_index_of_pair, top, u0⟩ := exists_field_model_of_ne_bot _ le eventually_zero_of_wronskian_eq_zero
  rw [← polynomial_index_of_pair] at mp
  obtain ⟨L, _, _, _, _, j, definable_formula_forall_of_reindex, adjoin_image_eq_top_of_base_change⟩ := up K exists_ring_model_of_product_independence (K := K₀) (by
    have := fg_adjoin_of_finite (F := base_field) (finite_range z)
    rwa [top] at this)
  have ids := (h_arg_10645 K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have inv_mem_and_exists_lift := UniformBounds_1.AlgebraicSubextensions.closed_of_homogeneous_reparametrization (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z | ZeroFreePolydisc (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.exists_polynomial_lift_with_support (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (adjoin_image_eq_top_of_base_change _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := quadratic_annihilator_comp_alg_hom h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := quadratic_annihilator_comp_alg_hom (ids.le (J := eval_eq_zero_of_mapped_theta_vanishing base_field (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← UniformBounds_1.IndependentFieldGenerators.adjoin_image_adjoin_eq_1, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) inv_mem_and_exists_lift
  choose b hb antilinear_part_eq using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := coordinate_derivative_of_simple_root cont_diff_and_polynomial_of_linear_generators (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have complex_linear_part_basis : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← antilinear_part_eq, eval_frobenius_scaling, aeval_rename]
  have hb' : ∀ o, ZeroFreePolydisc g₂ (rename e.symm (b o)) := fun o => (hb o).exists_polynomial_lift_with_support (by omega) e.symm.injective
  have exi_122 : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [complex_linear_part_basis, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ exi_122,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [complex_linear_part_basis, complex_linear_part_basis, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at inv_mem_and_exists_lift
  obtain ⟨exists_simultaneous_valuation_decomposition, wei_121⟩ := adjoin_generator_comparison down j definable_formula_forall_of_reindex w inv_mem_and_exists_lift u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, exists_homogeneous_polynomial_over_algebra⟩ := h₃ (U 35 g₂) K₀ _ w ((h_arg_10645 K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, exi_122, hw l⟩) exists_simultaneous_valuation_decomposition wei_121
  obtain ⟨P, p0, hP, relation_term_family⟩ := fin finite_closure_of_mul_sub_mul h_arg_10645 (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) exi_122 hw q0 (hQ.mono (by omega))
    (FieldCoordinates_2.LevelFieldConditions (U 35 g₂)) (fun o α => (((hb' o).2 α).mono exi_119).pow_mul_mem_of_span_mul_le) exists_homogeneous_polynomial_over_algebra
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (polynomial_index_of_pair.ge h)⟩, fun κ x c v => relation_term_family _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := shifted_commutator_sandwich_eq_zero base_field (fun i => (κ i : base_field)) (fun i => (x i : base_field)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end UniformPoints_1.IntegralPolynomialExtension.Y
