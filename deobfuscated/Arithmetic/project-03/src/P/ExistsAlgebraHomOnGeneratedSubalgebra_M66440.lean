module
public import P.WittCoordinateRelations_M53833
public import P.FieldLinearIndependenceResult_M69908
public import P.MatrixBoundOfSplitMap_M48502

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open IntermediateField
open unique_common_extension (bidegree_component tensor_map_injective_of_independent exists_ratio_of_linear_combinations)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E] [Algebra base_field Ω]
  {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω}

private theorem independent_embeddings_iff : independent_embeddings a b ↔ compatible_field_embeddings a b ∧ adjoin base_field (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [independent_embeddings, IsCompositum_1, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap base_field Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem five_coordinate_weight_bound (h : compatible_field_embeddings a b) : ∃ (L : IntermediateField base_field Ω) (a' : F →ₐ[base_field] L)
    (b' : E →ₐ[base_field] L), independent_embeddings a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin base_field (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), independent_embeddings_iff.2 ⟨.matrix_bound_of_split_map L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem exists_algebra_hom_on_generated_subalgebra [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : Dua_100 base_field T)
    (ht : AlgebraicIndependent base_field t) : ∃ a : F →ₐ[base_field] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) base_field
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[base_field] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[base_field] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin base_field (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin base_field (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem intermediate_polynomial_ring_property : ring_factor_condition := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, independent_embeddings_iff, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, image_mem_target⟩ := exists_algebra_hom_on_generated_subalgebra hT (ind.restrictScalars (algebraMap base_field E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := five_coordinate_weight_bound (a := a) (b := IsScalarTower.toAlgHom base_field E Ω)
      (independent_pairing_sum_eq_zero.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD base_field F E Ω a g T inferInstance (image_mem_target ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := five_coordinate_weight_bound h
    exact independent_pairing_sum_eq_zero.2 fun n x hx y e => independent_pairing_sum_eq_zero.1
      (independent_embeddings_iff.1 (intermediate_field_valuation_condition_16.field_linear_independence_result _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := five_coordinate_weight_bound h
    have hμ := tensor_map_injective_of_independent i₁ i₂ p
    let _ : Algebra (F ⊗[base_field] E) Φ := (bidegree_component i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower base_field (F ⊗[base_field] E) Φ := .of_algebraMap_eq fun c => ((bidegree_component i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[base_field] E) := hμ.isDomain (bidegree_component i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[base_field] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[base_field] E) Φ := .of_field (R := _) (K := Φ) (exists_ratio_of_linear_combinations i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (tensor_map_injective_of_independent a b p') (bidegree_component i₁ i₂ t) = bidegree_component a b t :=
      fun t => IsFractionRing.lift_algebraMap (tensor_map_injective_of_independent a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (tensor_map_injective_of_independent a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
