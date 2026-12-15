import P.ExistsRelationOfGeneralPosition_M22992

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField Polynomial w_arith.IntermediateFieldIndependence_2 IntegralClosureTower

theorem polynomial_intermediate_field_independence : linear_independence_condition_9 := by
  intro exists_map_of_projective_relations form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, h_loc_11411⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, trace_bound_of_entry_bounds, exists_weighted_homogeneous_monic_relation⟩ := canon g hg Ω F hG
  have := hG.has_100
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (exists_map_of_projective_relations.has_100.divisor_degree_1 Ω F t₀ fun c hc => trace_bound_of_entry_bounds (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : derivation_vanishes_on_generated_field Ω F, algebraMap Ω F μ ∈ exists_universal_chart_overlap Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (chart_overlap_hom hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have h_loc_23611 : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have h_loc_18392 : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (h_loc_23611 μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finrank_span_le_of_generic_relations hU hind ht₀ trace_bound_of_entry_bounds L (p (Fin.last n)) i.toRingHom (hpi _) h_loc_23611 h_loc_18392
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans exists_weighted_homogeneous_monic_relation⟩
  intro halg
  let : Algebra (derivation_vanishes_on_generated_field Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (derivation_vanishes_on_generated_field Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (derivation_vanishes_on_generated_field Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have h_integrable_31 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let ChainMatrixConditions := relative_algebraic_closure ℂ R K fun c => by rw [← i.commutes]; exact hR _ (h_integrable_31 _)
  have lie_filtration_index : ∀ μ, i μ ∈ ChainMatrixConditions := fun μ => hR _ (h_integrable_31 μ)
  have h_mem_1423 : ∀ l, p l ⟨t₀, ht₀⟩ ∈ ChainMatrixConditions → ∀ u, p l u ∈ ChainMatrixConditions := fun l ht u =>
    linear_independent_of_constants hU hind ht₀ trace_bound_of_entry_bounds ChainMatrixConditions.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) lie_filtration_index ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ ChainMatrixConditions := fun l =>
    h_mem_1423 _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h_loc_6968 : L ≤ ChainMatrixConditions := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact lie_filtration_index μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ ChainMatrixConditions := by
    obtain ⟨Q, h_ne_zero_368, hQ⟩ := halg
    refine is_algebraic_of_specialized_root (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr h_ne_zero_368) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact h_loc_6968 (Q.coeff m).2
  have h_ne_70 : ChainMatrixConditions = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact lie_filtration_index μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact h_mem_1423 _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (h_ne_70 ▸ IntermediateField.mem_top : x ∈ ChainMatrixConditions)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (derivation_vanishes_on_generated_field Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (derivation_vanishes_on_generated_field Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (derivation_vanishes_on_generated_field Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (derivation_vanishes_on_generated_field Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (derivation_vanishes_on_generated_field Ω F)).injective
  have : FaithfulSMul (derivation_vanishes_on_generated_field Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (derivation_vanishes_on_generated_field Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (derivation_vanishes_on_generated_field Ω F) (A := K)
  rw [h_loc_11411] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
