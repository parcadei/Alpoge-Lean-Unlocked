module
public import P.WittCoordinateRelations_M53833
public import P.AlgebraicIndependenceTransfer_M88073
public import P.CoeffMapZeroPreserving_M10661
public import P.FieldLinearIndependenceResult_M69908
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.InvMemOfResidueNeZero_M91192
public import P.AlgebraicOverAdjoin_M09806
public import P.ReductionEqResidueOfLeOne_M33805

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal

namespace independent_triple_of_composition

theorem valuation_bound_of_coordinate_map {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra base_field F] [Algebra base_field Φ]
    [Algebra base_field Ω] {g : ℕ} (i : F →ₐ[base_field] Φ) (l : Φ →ₐ[base_field] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : valued_embedding_condition i (map_of_equiv_add_smul w l) x) : valued_embedding_condition (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem is_algebraic_of_intermediate_field_subset {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end independent_triple_of_composition

private theorem ring_condition_of_semilinear_compatibility (hC : SemilinearNormComparison.has_valued_transcendence_basis) (hX : independent_triple_of_composition.algebraic_independence_transfer_1)
    (hR : independent_triple_of_composition.projected_element_mem_subfield_closure) : ring_compatibility_condition := by
  intro _ h_arg_14217 local_measure_eq hne_107 F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u height_bound_prod level_ne_one exc_100 h_le_3899 h_arg_6548 hme_109 h_arg_8128
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun level_ne_one z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun exc_100 z
  have hwl : valuation_compatible s (map_of_equiv_add_smul w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨WeightedColumnData, hle_123⟩ := h_le_3899
  obtain ⟨relation_witness_compatible, hme_102⟩ := h_arg_6548
  have h_loc_1919 : valued_embedding_condition e w (b ∘ WeightedColumnData) := (local_measure_eq F E Ω b e s w hw hme_109).2.1 g WeightedColumnData hle_123.pow_dvd_of_mem_sup_span
  have h_loc_21296 := (SemilinearNormComparison.valuation_norm_condition_holds_1 E Ω (e : E →+* Ω) w g (b ∘ WeightedColumnData) fun j => hle_123.frame.mem j).1 h_loc_1919
  have hco_100 : valued_embedding_condition i₁ (map_of_equiv_add_smul w l) (c ∘ relation_witness_compatible) :=
    (local_measure_eq F F Φ c i₁ s (map_of_equiv_add_smul w l) hwl h_arg_8128).2.1 g relation_witness_compatible hme_102.pow_dvd_of_mem_sup_span
  have h_loc_11998 : valued_embedding_condition (e.comp u) w ((l.comp c) ∘ relation_witness_compatible) := level_ne_one ▸ independent_triple_of_composition.valuation_bound_of_coordinate_map i₁ l w _ hco_100
  have h_loc_6168 := (SemilinearNormComparison.valuation_norm_condition_holds_1 F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ relation_witness_compatible)
    fun j => hme_102.frame.mem j).1 h_loc_11998
  have h_loc_1098 : SemilinearNormComparison.residue_subfield w (Set.range ((e.comp u) : F →+* Ω)) ≤ SemilinearNormComparison.residue_subfield w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have h_loc_11935 : IndependentTriple s (map_of_equiv_add_smul w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → base_field, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := hme_109 n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have h_loc_17436 : independent_embeddings i₂ i₁ := Dual.intermediate_field_valuation_condition_16.field_linear_independence_result _ _ _ _ _ _ _ _ height_bound_prod
  have h_loc_12958 : valuation_extension_compatible_1 s g (map_of_equiv_add_smul (map_of_equiv_add_smul w l) i₂) := by
    have e2 : map_of_equiv_add_smul (map_of_equiv_add_smul w l) i₂ = map_of_equiv_add_smul w b := by
      rw [← exc_100]
      rfl
    rw [e2]
    exact ⟨WeightedColumnData, hle_123⟩
  have h_loc_19293 := (hne_107 F F Φ i₂ i₁ s (map_of_equiv_add_smul w l) hwl g h_loc_17436 h_loc_12958 h_loc_11935).1
  set S : Set Φ := i₂ '' {x | map_of_equiv_add_smul w l (i₂ x) ≤ 1} ∪ i₁ '' {x | map_of_equiv_add_smul w l (i₁ x) ≤ 1}
  have h_le_73 : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set h_loc_7156 : Subfield κ := SemilinearNormComparison.residue_subfield w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField h_loc_7156 κ := IntermediateField.adjoin h_loc_7156 (Set.range (SemilinearNormComparison.prime_local_projector w ∘ b ∘ WeightedColumnData))
  have h_loc_597 : (Subfield.closure (Set.range (SemilinearNormComparison.prime_local_projector w ∘ b ∘ WeightedColumnData)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin h_loc_7156 _)
  have hsub : Subfield.closure (SemilinearNormComparison.prime_local_projector w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact independent_triple_of_composition.is_algebraic_of_intermediate_field_subset _ h_loc_7156 M h_loc_597 (hC F Ω b s w g WeightedColumnData hle_123 x ((h2 x) ▸ hx))
    · rw [h1]
      have h_mem_109 : SemilinearNormComparison.prime_local_projector w (e (u x)) ∈ h_loc_7156 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have h_mem_436 : SemilinearNormComparison.prime_local_projector w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, h_mem_109⟩
      exact isAlgebraic_algebraMap (⟨_, h_mem_436⟩ : M)
  have h_loc_8486 : ∀ j, IsAlgebraic M ((SemilinearNormComparison.prime_local_projector w ∘ (l.comp c) ∘ relation_witness_compatible) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S h_le_73 h_loc_19293 (c (relation_witness_compatible j)) (hme_102.frame.mem j)))
  have h_loc_5245 := hX κ h_loc_7156 (SemilinearNormComparison.residue_subfield w (Set.range (e : E →+* Ω))) g _ _ h_loc_1098 h_loc_6168 h_loc_21296 h_loc_8486
  have hG : valued_embedding_condition e w ((l.comp c) ∘ relation_witness_compatible) :=
    (SemilinearNormComparison.valuation_norm_condition_holds_1 E Ω (e : E →+* Ω) w g ((l.comp c) ∘ relation_witness_compatible) fun j => hme_102.frame.mem j).2 h_loc_5245
  exact h_arg_14217 F E Ω (l.comp c) e s w hw g relation_witness_compatible ⟨relation_witness_compatible, hme_102⟩ hG

public theorem ring_compatibility : ring_compatibility_condition :=
  ring_condition_of_semilinear_compatibility SemilinearNormComparison.exists_valued_transcendence_basis independent_triple_of_composition.intermediate_field_integer_condition_1 independent_triple_of_composition.field_valuation_compatibility_2

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
