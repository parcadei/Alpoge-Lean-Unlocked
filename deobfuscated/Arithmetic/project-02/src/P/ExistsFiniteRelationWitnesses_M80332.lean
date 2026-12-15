import P.ExistsFiniteBihomogeneousRelations_M11656

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

theorem finite_family_valuation_condition : valuation_comparison_condition_42 := by
  intro F M σ τ _ _ _ _ _ z y hz h
  have hi : (AlgebraicIndependent.matroid F M).Indep (range z) := hz.to_subtype_range
  have := (hi.encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid F M).closure (range y)) (by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact isAlgebraic_adjoin_iff.1 (h i))).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [← image_univ, ← image_univ, hz.injective.encard_image] at this
  have := this.trans (encard_image_le _ _)
  rw [encard_univ, encard_univ, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at this
  exact_mod_cast this

theorem integral_matrix_condition_8 : integral_matrix_condition_2 := by
  intro hE F M _ _ _
  refine ⟨fun ⟨S, hS⟩ => ?_, fun m x y hx hy => ⟨hy, ?_⟩⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin F (S : Set M)) M :=
      ⟨fun z => isAlgebraic_adjoin_iff.1 (is_algebraic_of_mem_intermediate_field (hS ▸ mem_top))⟩
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (S : Set M)
    have := (S.finite_toSet.subset ht).fintype
    refine ⟨_, Subtype.val ∘ (Fintype.equivFin t).symm, hb.1.comp _ (Equiv.injective _), ?_⟩
    rw [(Equiv.surjective _).range_comp]
    refine finite_dimensional_of_finite_adjoin S.finite_toSet (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff _ _ z).2 ?_)
      fun z _ => hb.isAlgebraic_field.1 z
    exact adjoin.mono F _ _ subset_union_right (hS ▸ mem_top)
  · obtain ⟨T, hT⟩ := hx.exists_finite_bihomogeneous_relations
    refine finite_dimensional_of_finite_adjoin ((finite_range x).union T.finite_toSet)
      (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff _ _ z).2 (adjoin.mono F _ _ subset_union_right (hT ▸ mem_top)))
      fun z _ => by_contra fun hz => ?_
    simpa using hE F M _ _ _ x (algebraic_independent_option hy hz) fun _ => hx.hypersurface_bound_of_jacobian _

theorem finite_extension_valuation_condition : valuation_embedding_condition_1 := by
  intro hE F M E _ _ _ _ _ _ _ r x S z hx hz hm u u' hu
  by_contra hu'
  have h1 := algebraic_independent_option hz (u := algebraMap M E u) fun h => hu ((is_algebraic_adjoin_adjoin_iff_1 _ _ _).1 h)
  have h2 := algebraic_independent_option h1 (u := algebraMap M E u') fun h => hu' (by
    rwa [range_option_elim, is_algebraic_adjoin_adjoin_iff_1, ← union_assoc, ← is_algebraic_adjoin_adjoin_iff_1] at h)
  have hM : ∀ c, IsAlgebraic (adjoin (adjoin F S) (range (algebraMap M E ∘ x))) (algebraMap M E c) := fun c => by
    rw [is_algebraic_adjoin_adjoin_iff_1, range_comp]
    exact is_algebraic_of_subalgebra_inclusion subset_union_right (equivariant_orbit_linear_map (IsScalarTower.toAlgHom F M E) (hx.hypersurface_bound_of_jacobian c))
  have := hE _ E _ _ _ (algebraMap M E ∘ x) h2 (by
    rintro (_ | _ | j)
    exacts [hM _, hM _, is_algebraic_of_mem_adjoin hM (fun w hw => is_algebraic_of_mem_intermediate_field
      ((mem_adjoin_adjoin_iff _ _ _).2 (subset_adjoin _ _ (.inl hw)))) (hm j)])
  simp at this

theorem valuation_linear_independence_6 : valuation_independence_of_coordinate_frame := by
  intro F M E _ _ _ _ _ _ _ σ τ x W hx hW
  have hs := finite_system_trace_bound (hx.free.sumElim_comp hW.free) (range .inl) .inr Sum.inr_injective (by simp)
  rw [← range_comp] at hs
  refine ⟨hs, ?_⟩
  obtain ⟨T, hT⟩ := hx.exists_finite_bihomogeneous_relations
  let f := IsScalarTower.toAlgHom F M E
  have hr : (range fun i => algebraMap M E (x i)) = f '' range x := range_comp f x
  rw [finite_dimensional_adjoin_union_iff, hr]
  refine finite_dimensional_of_finite_adjoin (T.finite_toSet.image f) (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff _ _ z).2 ?_) ?_
  · have hz : z ∈ adjoin M (range W) := hW.top ▸ mem_top
    refine (Subfield.closure_le (t := (adjoin F _).toSubfield)).2 ?_ hz
    rintro _ (⟨c, rfl⟩ | hc)
    · refine adjoin.mono F _ _ ?_ (algebra_map_mem_adjoin f (z := c) (hT ▸ mem_top))
      rw [union_assoc, image_union]
      exact subset_union_right
    · exact subset_adjoin _ _ (.inl (.inl hc))
  · rintro _ ⟨c, -, rfl⟩
    exact is_algebraic_of_subalgebra_inclusion subset_union_right (equivariant_orbit_linear_map f (hx.hypersurface_bound_of_jacobian c))

theorem exists_finite_relation_witnesses : independence_of_projective_valuation_bounds := by
  intro hB hR hF F M E _ _ _ _ _ _ _ m x W A hx hW hA
  have h := (hB _ E).2 m _ _ (hR F M E _ _ x W hx hW) (hF F M E m x W A hx hW hA)
  refine ⟨coeff_eq_zero_of_monomial_sum (hW.free.restrictScalars (algebraMap F M).injective) h.free, ?_⟩
  rw [field_range_le_of_ratios_generate, Sum.elim_range, ← finite_dimensional_adjoin_union_iff]
  exact h.fin

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
