module
public import P.WittCoordinateRelations_M53833
public import P.MonomialFamilySpan_M82976
public import P.ExistsRatioOfLinearCombinations_M44259

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra base_field F] [Algebra base_field E]
  [Algebra base_field E'] [Algebra base_field Ω] [Algebra base_field Ω'] {g : ℕ}

public theorem independent_pairing_sum_eq_zero {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} : compatible_field_embeddings a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent base_field x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem compatible_field_embeddings.comp {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} (h : compatible_field_embeddings a b) (k : E' →ₐ[base_field] E) :
    compatible_field_embeddings a (b.comp k) :=
  independent_pairing_sum_eq_zero.2 fun n x hx y e i => by simpa using independent_pairing_sum_eq_zero.1 h n x hx (k ∘ y) e i

public theorem compatible_field_embeddings.matrix_bound_of_split_map {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} (l : Ω →ₐ[base_field] Ω')
    (h : compatible_field_embeddings (l.comp a) (l.comp b)) : compatible_field_embeddings a b :=
  independent_pairing_sum_eq_zero.2 fun n x hx y e => independent_pairing_sum_eq_zero.1 h n x hx y (by simpa using congrArg l e)

private theorem compatible_embeddings_of_adjoin_eq_top (hD : independent_triple_valuation_condition) {c c' : F →ₐ[base_field] Ω} {e : E →ₐ[base_field] Ω} {T : Fin g → F}
    (hT : Dua_100 base_field T) (p : independent_embeddings c e) (top : adjoin base_field (Set.range c' ∪ Set.range e) = ⊤) : compatible_field_embeddings c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := base_field) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := unique_common_extension.linear_independent_of_independent_embeddings c e p (number_field_point_condition.monomial_family_span hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin base_field (Set.range T) ≤ (L.restrictScalars base_field).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin base_field (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have algebraic_relation_of_cofinite_specializations : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ algebraic_relation_of_cofinite_specializations _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin base_field (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin base_field (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact algebraic_relation_of_cofinite_specializations z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD base_field F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem integral_intermediate_ring_property : witt_relation_ring_hypothesis := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin base_field (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin base_field (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[base_field] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[base_field] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.matrix_bound_of_split_map L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := compatible_embeddings_of_adjoin_eq_top hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField base_field Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, exists_theta_mem_mul_with_smul_identity⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
